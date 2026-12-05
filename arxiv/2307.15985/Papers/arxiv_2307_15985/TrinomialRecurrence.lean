module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukesh Kumar Nagar, Arbind Kumar Lal,
   Sivaramakrishnan Sivasubramanian, "Inequalities among two rowed immanants of the
   $q$-Laplacian of Trees and Odd height peaks in generalized Dyck paths", arXiv:2307.15985,
   https://arxiv.org/abs/2307.15985, DOI: https://doi.org/10.1080/10236198.2022.2035727.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Trinomial Coefficients, Last-Row Recurrences, and Ratio Inequalities

This module formalizes the generalized trinomial coefficients
$p_{\ell,k}(c) = [X^k](1 + c X + X^2)^\ell$, the specialization $p_{\ell,k} = p_{\ell,k}(1)$,
the successive differences $\mathrm{last}_{\ell,k} = p_{\ell,k} - p_{\ell,k-1}$ truncated to
$0 \le k \le \ell$, the mediant inequalities, the differential and step recurrences, the
repaired last-row ratio monotonicity results (`lem:ank:rec:2` for $\ell \ge 7$ and $\ell = 5$, and
`cor:ank:rec` for $r + 6 \le \ell$), the table `example:tab_last` for $0 \le \ell, k \le 9$, and
the full unconditional proof of `lem:ank:rec` for all $\ell \ge 3$ and $0 \le k \le \ell - 1$.

## Main declarations

- `trinomCoeff`, `pCoeff`, `trinomDiff`, `lastEntry`, `lastTable`: generalized trinomial
  coefficients, successive differences, and the truncated last-row table.
- `trinomCoeff_succ`, `trinomCoeff_palindromic`, `trinomCoeff_two_eq_choose`,
  `trinomCoeff_pos`, `trinomDiff_pos`, `lastTable_recurrence_lt`, `lastTable_self`:
  recurrence, palindromicity, binomial specialization at $c = 2$, positivity, and repaired
  last-row recurrences.
- `lem_ineq`, `lem_frac_3`, `lem_frac_3_rat`: mediant inequalities.
- `trinom_deriv_rec`, `trinom_step_identity`, `pCoeff_central_ratio_bounds`: differential
  recurrence, step identity, and central trinomial ratio bounds.
- `example_tab_last`, `lem_ank_rec_2_repaired`, `lem_ank_rec_2_repaired_int`,
  `lem_ank_rec_2_five`, `cor_ank_rec_part1_repaired`, `cor_ank_rec_part1_five`,
  `cor_ank_rec_part2_repaired`, `lem_ank_rec`, `lem_ank_rec_div`, `lem_ank_rec_int`: main table
  and ratio inequalities.
-/

public section

namespace Papers.arxiv_2307_15985

open Polynomial

/-! ### Generalized trinomial coefficients and successive differences -/

/-- The coefficient of $X^k$ in $(1 + c X + X^2)^\ell$, extended by $0$ for $k < 0$. -/
noncomputable def trinomCoeff (c ℓ : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then ((1 + (c : ℤ) • Polynomial.X + Polynomial.X ^ 2) ^ ℓ).coeff k.toNat else 0

/-- Definitional expansion of `trinomCoeff`. -/
theorem trinomCoeff_def (c ℓ : ℕ) (k : ℤ) :
    trinomCoeff c ℓ k =
      if 0 ≤ k then
        ((1 + (c : ℤ) • Polynomial.X + Polynomial.X ^ 2) ^ ℓ).coeff k.toNat
      else 0 := by
  rw [trinomCoeff]

/-- `trinomCoeff` vanishes for negative exponents. -/
@[simp, grind =]
theorem trinomCoeff_of_neg {c ℓ : ℕ} {k : ℤ} (hk : k < 0) : trinomCoeff c ℓ k = 0 := by
  rw [trinomCoeff_def, ite_eq_right (not_le.mpr hk)]

/-- Evaluation of `trinomCoeff` at nonnegative exponents. -/
theorem trinomCoeff_of_nonneg {c ℓ : ℕ} {k : ℤ} (hk : 0 ≤ k) :
    trinomCoeff c ℓ k = ((1 + (c : ℤ) • Polynomial.X + Polynomial.X ^ 2) ^ ℓ).coeff k.toNat := by
  rw [trinomCoeff_def, ite_eq_left hk]

/-- At $\ell = 0$, only the constant term $k = 0$ is nonzero. -/
@[simp, grind =]
theorem trinomCoeff_zero_ell (c : ℕ) (k : ℤ) :
    trinomCoeff c 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : 0 ≤ k
  · rw [trinomCoeff_of_nonneg hk, pow_zero, Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [show k.toNat ≠ 0 by omega, hk0]
  · have hkn : k < 0 := not_le.mp hk
    rw [trinomCoeff_of_neg hkn, ite_eq_right (ne_of_lt hkn)]

private lemma coeff_mul_trinomBase (p : ℤ[X]) (c n : ℕ) :
    (p * (1 + (c : ℤ) • Polynomial.X + Polynomial.X ^ 2)).coeff n =
      p.coeff n + (if 1 ≤ n then (c : ℤ) * p.coeff (n - 1) else 0) +
        (if 2 ≤ n then p.coeff (n - 2) else 0) := by
  have h1 : p * (1 + (c : ℤ) • Polynomial.X + Polynomial.X ^ 2) =
      p + (c : ℤ) • (p * Polynomial.X ^ 1) + p * Polynomial.X ^ 2 := by
    rw [pow_one, mul_add, mul_add, mul_one, mul_smul_comm]
  rw [h1, Polynomial.coeff_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
  simp

/-- Three-term recurrence for `trinomCoeff` in $\ell$. -/
theorem trinomCoeff_succ (c ℓ : ℕ) (k : ℤ) :
    trinomCoeff c (ℓ + 1) k =
      trinomCoeff c ℓ k + (c : ℤ) * trinomCoeff c ℓ (k - 1) + trinomCoeff c ℓ (k - 2) := by
  by_cases hk0 : 0 ≤ k
  · rw [trinomCoeff_of_nonneg hk0, pow_succ, coeff_mul_trinomBase, ← trinomCoeff_of_nonneg hk0]
    by_cases hk1 : 1 ≤ k
    · have hk1n : 1 ≤ k.toNat := by omega
      have h1 : (k - 1).toNat = k.toNat - 1 := by omega
      rw [ite_eq_left hk1n, ← h1, ← trinomCoeff_of_nonneg (by omega : 0 ≤ k - 1)]
      by_cases hk2 : 2 ≤ k
      · have hk2n : 2 ≤ k.toNat := by omega
        have h2 : (k - 2).toNat = k.toNat - 2 := by omega
        rw [ite_eq_left hk2n, ← h2, ← trinomCoeff_of_nonneg (by omega : 0 ≤ k - 2)]
      · rw [ite_eq_right (by omega : ¬ 2 ≤ k.toNat),
          trinomCoeff_of_neg (by omega : k - 2 < 0), add_zero]
    · rw [ite_eq_right (by omega : ¬ 1 ≤ k.toNat),
        ite_eq_right (by omega : ¬ 2 ≤ k.toNat),
        trinomCoeff_of_neg (by omega : k - 1 < 0), trinomCoeff_of_neg (by omega : k - 2 < 0)]
      ring
  · have hkn : k < 0 := not_le.mp hk0
    rw [trinomCoeff_of_neg hkn, trinomCoeff_of_neg hkn,
      trinomCoeff_of_neg (by omega : k - 1 < 0),
      trinomCoeff_of_neg (by omega : k - 2 < 0)]
    ring

/-- Vanishing of `trinomCoeff` above degree $2\ell$. -/
theorem trinomCoeff_eq_zero_of_gt {c ℓ : ℕ} {k : ℤ} (hk : (2 * ℓ : ℤ) < k) :
    trinomCoeff c ℓ k = 0 := by
  induction ℓ generalizing k with
  | zero => rw [trinomCoeff_zero_ell, ite_eq_right (by omega)]
  | succ ℓ ih => rw [trinomCoeff_succ, ih (by omega), ih (by omega), ih (by omega)]; ring

/-- Nonnegativity of `trinomCoeff` for `c : ℕ`. -/
theorem trinomCoeff_nonneg (c ℓ : ℕ) (k : ℤ) : 0 ≤ trinomCoeff c ℓ k := by
  induction ℓ generalizing k with
  | zero => rw [trinomCoeff_zero_ell]; split_ifs <;> norm_num
  | succ ℓ ih =>
    rw [trinomCoeff_succ]
    have h0 := ih k; have h1 := ih (k - 1); have h2 := ih (k - 2)
    have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg c
    nlinarith

/-- Unconditional palindromic symmetry of `trinomCoeff`. -/
theorem trinomCoeff_symm (c ℓ : ℕ) (k : ℤ) :
    trinomCoeff c ℓ (2 * ℓ - k) = trinomCoeff c ℓ k := by
  induction ℓ generalizing k with
  | zero => simp [trinomCoeff_zero_ell]
  | succ ℓ ih =>
    rw [trinomCoeff_succ, trinomCoeff_succ]
    have h0 : 2 * ((ℓ + 1 : ℕ) : ℤ) - k = 2 * (ℓ : ℤ) - (k - 2) := by push_cast; ring
    have h1 : 2 * (ℓ : ℤ) - (k - 2) - 1 = 2 * (ℓ : ℤ) - (k - 1) := by ring
    have h2 : 2 * (ℓ : ℤ) - (k - 2) - 2 = 2 * (ℓ : ℤ) - k := by ring
    rw [h0, h1, h2, ih (k - 2), ih (k - 1), ih k]; ring

/-- Palindromic symmetry of `trinomCoeff` on `[0, 2 * ℓ]`. -/
theorem trinomCoeff_palindromic {c ℓ : ℕ} {k : ℤ} (_hk0 : 0 ≤ k) (_hk : k ≤ 2 * ℓ) :
    trinomCoeff c ℓ (2 * ℓ - k) = trinomCoeff c ℓ k :=
  trinomCoeff_symm c ℓ k

/-- Specialization of `trinomCoeff` at $c = 2$ to binomial coefficients $\binom{2\ell}{k}$. -/
theorem trinomCoeff_two_eq_choose (ℓ : ℕ) (k : ℤ) :
    trinomCoeff 2 ℓ k = if 0 ≤ k then ((2 * ℓ).choose k.toNat : ℤ) else 0 := by
  by_cases hk : 0 ≤ k
  · rw [trinomCoeff_of_nonneg hk, ite_eq_left hk]
    have hbase : (1 + ((2 : ℕ) : ℤ) • Polynomial.X + Polynomial.X ^ 2 : ℤ[X]) =
        (1 + Polynomial.X) ^ 2 := by
      ext n; simp [add_sq, two_smul]; ring
    rw [hbase, ← pow_mul, Polynomial.coeff_one_add_X_pow]
  · rw [trinomCoeff_of_neg (not_le.mp hk), ite_eq_right hk]

/-- Strict positivity of `trinomCoeff` on $0 \le k \le 2\ell$ whenever $1 \le c$. -/
theorem trinomCoeff_pos {c ℓ : ℕ} {k : ℤ} (hc : 1 ≤ c) (hk0 : 0 ≤ k) (hk : k ≤ 2 * ℓ) :
    0 < trinomCoeff c ℓ k := by
  induction ℓ generalizing k with
  | zero =>
    have hk_eq : k = 0 := by omega
    subst hk_eq; simp
  | succ ℓ ih =>
    rw [trinomCoeff_succ]
    have hn0 := trinomCoeff_nonneg c ℓ k
    have hn1 := trinomCoeff_nonneg c ℓ (k - 1)
    have hn2 := trinomCoeff_nonneg c ℓ (k - 2)
    have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
    by_cases hle : k ≤ 2 * ℓ
    · have hp := ih hk0 hle; nlinarith
    · by_cases heq1 : k = 2 * ℓ + 1
      · have hp := ih (by omega : 0 ≤ k - 1) (by omega : k - 1 ≤ 2 * ℓ); nlinarith
      · have hp := ih (by omega : 0 ≤ k - 2) (by omega : k - 2 ≤ 2 * ℓ); nlinarith

/-- Evaluation at $k = 0$: `trinomCoeff c ℓ 0 = 1`. -/
@[simp, grind =]
theorem trinomCoeff_zero_right (c ℓ : ℕ) : trinomCoeff c ℓ 0 = 1 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [trinomCoeff_succ, ih, trinomCoeff_of_neg (by omega), trinomCoeff_of_neg (by omega)]
    ring

/-- Evaluation at $k = 1$: `trinomCoeff c ℓ 1 = c * ℓ`. -/
@[simp]
theorem trinomCoeff_one_right (c ℓ : ℕ) : trinomCoeff c ℓ 1 = (c : ℤ) * ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [trinomCoeff_succ, ih, show (1 : ℤ) - 1 = 0 by ring, trinomCoeff_zero_right,
      trinomCoeff_of_neg (by omega)]
    push_cast; ring

/-- Closed form for `2 * trinomCoeff c ℓ 2`. -/
theorem trinomCoeff_two_right (c ℓ : ℕ) :
    2 * trinomCoeff c ℓ 2 = 2 * (ℓ : ℤ) + (c : ℤ) ^ 2 * ℓ * (ℓ - 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [trinomCoeff_succ, mul_add, mul_add, ih, show (2 : ℤ) - 1 = 1 by ring,
      show (2 : ℤ) - 2 = 0 by ring, trinomCoeff_one_right, trinomCoeff_zero_right]
    push_cast; ring

/-- The $p_{\ell,k}$ notation of Section `sec:main_thm`: `trinomCoeff 1 ℓ k`. -/
noncomputable def pCoeff (ℓ : ℕ) (k : ℤ) : ℤ :=
  trinomCoeff 1 ℓ k

/-- Definitional expansion of `pCoeff`. -/
theorem pCoeff_def (ℓ : ℕ) (k : ℤ) : pCoeff ℓ k = trinomCoeff 1 ℓ k := by
  rw [pCoeff]

/-- Successive difference $p_{\ell,k}(c) - p_{\ell,k-1}(c)$. -/
noncomputable def trinomDiff (c ℓ : ℕ) (k : ℤ) : ℤ :=
  trinomCoeff c ℓ k - trinomCoeff c ℓ (k - 1)

/-- Definitional expansion of `trinomDiff`. -/
theorem trinomDiff_def (c ℓ : ℕ) (k : ℤ) :
    trinomDiff c ℓ k = trinomCoeff c ℓ k - trinomCoeff c ℓ (k - 1) := by
  rw [trinomDiff]

/-- Untruncated last-row entry `lastEntry ℓ k = p_{ℓ,k} - p_{ℓ,k-1}`. -/
noncomputable def lastEntry (ℓ : ℕ) (k : ℤ) : ℤ :=
  trinomDiff 1 ℓ k

/-- Definitional expansion of `lastEntry`. -/
theorem lastEntry_def (ℓ : ℕ) (k : ℤ) : lastEntry ℓ k = trinomDiff 1 ℓ k := by
  rw [lastEntry]

/-- Truncated last-row entry $\mathrm{last}_{\ell,k}$, equal to $p_{\ell,k} - p_{\ell,k-1}$ for
$0 \le k \le \ell$ and $0$ outside $[0, \ell]$. -/
noncomputable def lastTable (ℓ : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k ∧ k ≤ ℓ then lastEntry ℓ k else 0

/-- Definitional expansion of `lastTable`. -/
theorem lastTable_def (ℓ : ℕ) (k : ℤ) :
    lastTable ℓ k = if 0 ≤ k ∧ k ≤ ℓ then lastEntry ℓ k else 0 := by
  rw [lastTable]

/-- Evaluation of `lastTable` on $0 \le k \le \ell$. -/
@[simp]
theorem lastTable_of_mem {ℓ : ℕ} {k : ℤ} (hk0 : 0 ≤ k) (hk : k ≤ ℓ) :
    lastTable ℓ k = lastEntry ℓ k := by
  rw [lastTable_def, ite_eq_left ⟨hk0, hk⟩]

/-- Vanishing of `lastTable` outside $0 \le k \le \ell$. -/
@[simp]
theorem lastTable_of_not_mem {ℓ : ℕ} {k : ℤ} (hk : ¬ (0 ≤ k ∧ k ≤ ℓ)) :
    lastTable ℓ k = 0 := by
  rw [lastTable_def, ite_eq_right hk]

/-- Base value `lastEntry 0 0 = 1`. -/
@[simp]
theorem lastEntry_zero_zero : lastEntry 0 0 = 1 := by
  simp [lastEntry_def, trinomDiff_def]

/-- Base value `lastEntry 1 0 = 1`. -/
@[simp]
theorem lastEntry_one_zero : lastEntry 1 0 = 1 := by
  simp [lastEntry_def, trinomDiff_def]

/-- Boundary value `lastEntry 1 1 = 0`. -/
@[simp]
theorem lastEntry_one_one : lastEntry 1 1 = 0 := by
  simp [lastEntry_def, trinomDiff_def]

private lemma trinomDiff_succ (c ℓ : ℕ) (k : ℤ) :
    trinomDiff c (ℓ + 1) k =
      trinomDiff c ℓ k + (c : ℤ) * trinomDiff c ℓ (k - 1) + trinomDiff c ℓ (k - 2) := by
  simp only [trinomDiff_def, trinomCoeff_succ]
  rw [show k - 1 - 1 = k - 2 by ring, show k - 1 - 2 = k - 2 - 1 by ring]
  ring

private lemma trinomDiff_one_self (ℓ : ℕ) :
    trinomDiff 1 (ℓ + 1) (ℓ + 1) = trinomDiff 1 ℓ (ℓ - 1) := by
  simp only [trinomDiff_def, trinomCoeff_succ]
  have hsym : trinomCoeff 1 ℓ ((ℓ : ℤ) + 1) = trinomCoeff 1 ℓ ((ℓ : ℤ) - 1) := by
    have := (trinomCoeff_symm 1 ℓ ((ℓ : ℤ) + 1)).symm
    rwa [show 2 * (ℓ : ℤ) - ((ℓ : ℤ) + 1) = (ℓ : ℤ) - 1 by ring] at this
  rw [show (ℓ : ℤ) + 1 - 1 = ℓ by ring, show (ℓ : ℤ) + 1 - 2 = (ℓ : ℤ) - 1 by ring,
    show (ℓ : ℤ) - 1 - 1 = (ℓ : ℤ) - 2 by ring, hsym]
  ring

/-- Positivity of `trinomDiff 1 ℓ k` for $\ell \ge 2$ and $0 \le k \le \ell$. -/
theorem trinomDiff_pos {ℓ : ℕ} {k : ℤ} (hℓ : 2 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k ≤ ℓ) :
    0 < trinomDiff 1 ℓ k := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  clear hℓ
  induction m generalizing k with
  | zero =>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp [trinomDiff_def]
    · simp [trinomDiff_def]
    · have h2 : trinomCoeff 1 2 2 = 3 := by
        have := trinomCoeff_two_right 1 2; norm_num at this; linarith
      rw [trinomDiff_def, show (2 : ℤ) - 1 = 1 by ring, trinomCoeff_one_right, h2]; norm_num
  | succ m ih =>
    by_cases htop : k = (m + 3 : ℕ)
    · subst htop
      have hstep : trinomDiff 1 (m + 3) (m + 3 : ℕ) = trinomDiff 1 (m + 2) (m + 1 : ℕ) := by
        have := trinomDiff_one_self (m + 2)
        push_cast at this ⊢
        rw [show (m : ℤ) + 2 + 1 = m + 3 by ring,
          show (m : ℤ) + 2 - 1 = m + 1 by ring] at this
        exact this
      rw [hstep]; exact ih (by omega) (by omega)
    · rw [show m + 1 + 2 = (m + 2) + 1 by omega, trinomDiff_succ, Nat.cast_one, one_mul]
      have h0 : 0 < trinomDiff 1 (m + 2) k := ih hk0 (by omega)
      have h1 : 0 ≤ trinomDiff 1 (m + 2) (k - 1) := by
        by_cases hk1 : 0 ≤ k - 1
        · exact le_of_lt (ih hk1 (by omega))
        · simp [trinomDiff_def, trinomCoeff_of_neg (by omega : k - 1 < 0),
            trinomCoeff_of_neg (by omega : k - 1 - 1 < 0)]
      have h2 : 0 ≤ trinomDiff 1 (m + 2) (k - 2) := by
        by_cases hk2 : 0 ≤ k - 2
        · exact le_of_lt (ih hk2 (by omega))
        · simp [trinomDiff_def, trinomCoeff_of_neg (by omega : k - 2 < 0),
            trinomCoeff_of_neg (by omega : k - 2 - 1 < 0)]
      linarith

/-- Positivity of `trinomDiff 1 ℓ k` for $\ell \ge 1$ and $0 \le k < \ell$. -/
theorem trinomDiff_pos_of_lt {ℓ : ℕ} {k : ℤ} (hℓ : 1 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k < ℓ) :
    0 < trinomDiff 1 ℓ k := by
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have h1 := lastEntry_one_zero; rw [lastEntry_def] at h1; omega
  · exact trinomDiff_pos (by omega) hk0 (by omega)

/-- Positivity of `lastTable ℓ k` for $\ell \ge 2$ and $0 \le k \le \ell$. -/
theorem lastTable_pos {ℓ : ℕ} {k : ℤ} (hℓ : 2 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k ≤ ℓ) :
    0 < lastTable ℓ k := by
  rw [lastTable_of_mem hk0 hk, lastEntry_def]; exact trinomDiff_pos hℓ hk0 hk

/-- Positivity of `lastTable ℓ k` for $\ell \ge 1$ and $0 \le k < \ell$. -/
theorem lastTable_pos_of_lt {ℓ : ℕ} {k : ℤ} (hℓ : 1 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k < ℓ) :
    0 < lastTable ℓ k := by
  rw [lastTable_of_mem hk0 (le_of_lt hk), lastEntry_def]; exact trinomDiff_pos_of_lt hℓ hk0 hk

/-- Repaired Part (1) of `lem:ank:rec:1`: for $\ell \ge 2$ and $0 \le k < \ell$,
$\mathrm{last}_{\ell,k} = \mathrm{last}_{\ell-1,k} + \mathrm{last}_{\ell-1,k-1} +
\mathrm{last}_{\ell-1,k-2}$. -/
theorem lastTable_recurrence_lt {ℓ : ℕ} {k : ℤ} (hℓ : 2 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k < ℓ) :
    lastTable ℓ k =
      lastTable (ℓ - 1) k + lastTable (ℓ - 1) (k - 1) + lastTable (ℓ - 1) (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel, lastTable_of_mem hk0 (le_of_lt hk), lastEntry_def, trinomDiff_succ]
  have ha : lastTable m k = trinomDiff 1 m k := by
    rw [lastTable_of_mem hk0 (by omega), lastEntry_def]
  have hb : lastTable m (k - 1) = trinomDiff 1 m (k - 1) := by
    by_cases h1 : 0 ≤ k - 1
    · rw [lastTable_of_mem h1 (by omega), lastEntry_def]
    · rw [lastTable_of_not_mem (by omega), trinomDiff_def,
        trinomCoeff_of_neg (by omega), trinomCoeff_of_neg (by omega), sub_zero]
  have hc : lastTable m (k - 2) = trinomDiff 1 m (k - 2) := by
    by_cases h2 : 0 ≤ k - 2
    · rw [lastTable_of_mem h2 (by omega), lastEntry_def]
    · rw [lastTable_of_not_mem (by omega), trinomDiff_def,
        trinomCoeff_of_neg (by omega), trinomCoeff_of_neg (by omega), sub_zero]
  rw [ha, hb, hc, Nat.cast_one, one_mul]

/-- Repaired diagonal identity for $k = \ell \ge 2$:
$\mathrm{last}_{\ell,\ell} = \mathrm{last}_{\ell-1,\ell-2}$. -/
theorem lastTable_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    lastTable ℓ ℓ = lastTable (ℓ - 1) ((ℓ : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel, lastTable_of_mem (by positivity) le_rfl, lastEntry_def]
  have hdiag := trinomDiff_one_self m
  push_cast at hdiag ⊢
  rw [hdiag, show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring,
    lastTable_of_mem (by omega) (by omega), lastEntry_def]

/-- Binomial difference identity for $c = 2$ at $k \ge 0$. -/
theorem trinomDiff_two_eq_choose {ℓ : ℕ} {k : ℤ} (hk0 : 0 ≤ k) :
    trinomDiff 2 ℓ k =
      ((2 * ℓ).choose k.toNat : ℤ) -
        (if 1 ≤ k then ((2 * ℓ).choose (k - 1).toNat : ℤ) else 0) := by
  rw [trinomDiff_def, trinomCoeff_two_eq_choose, ite_eq_left hk0, trinomCoeff_two_eq_choose]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Positivity of `trinomDiff 2 ℓ k` for $\ell \ge 1$ and $0 \le k \le \ell$. -/
theorem trinomDiff_two_pos {ℓ : ℕ} {k : ℤ} (hℓ : 1 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k ≤ ℓ) :
    0 < trinomDiff 2 ℓ k := by
  rw [trinomDiff_two_eq_choose hk0]
  by_cases h1 : 1 ≤ k
  · rw [ite_eq_left h1]
    set m := (k - 1).toNat
    rw [show k.toNat = m + 1 by omega]
    have hpos : 0 < (2 * ℓ).choose m := Nat.choose_pos (by omega)
    have hrec := Nat.choose_succ_right_eq (2 * ℓ) m
    have hmul : (2 * ℓ).choose m * (m + 1) < (2 * ℓ).choose (m + 1) * (m + 1) := by
      rw [hrec]; exact Nat.mul_lt_mul_of_pos_left (by omega : m + 1 < 2 * ℓ - m) hpos
    exact sub_pos.mpr (by exact_mod_cast Nat.lt_of_mul_lt_mul_right hmul)
  · rw [ite_eq_right h1, show k.toNat = 0 by omega, Nat.choose_zero_right]; norm_num

/-! ### Computable DP for `trinomCoeff` and `example_tab_last` -/

private def addLists : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addLists xs ys

private lemma getD_addLists (xs ys : List ℤ) (i : ℕ) :
    (addLists xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp [addLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists]
    | cons y ys =>
      cases i with
      | zero => simp [addLists]
      | succ i => simp only [addLists, List.getD_cons_succ]; exact ih ys i

private def stepRow (c : ℕ) (xs : List ℤ) : List ℤ :=
  addLists xs (addLists (0 :: xs.map ((c : ℤ) * ·)) (0 :: 0 :: xs))

private lemma getD_map_mul (c : ℕ) (xs : List ℤ) (i : ℕ) :
    (xs.map ((c : ℤ) * ·)).getD i 0 = (c : ℤ) * xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

private lemma getD_stepRow (c : ℕ) (xs : List ℤ) (i : ℕ) :
    (stepRow c xs).getD i 0 =
      xs.getD i 0 + (if 1 ≤ i then (c : ℤ) * xs.getD (i - 1) 0 else 0) +
        (if 2 ≤ i then xs.getD (i - 2) 0 else 0) := by
  rw [stepRow, getD_addLists, getD_addLists]
  rcases i with _ | _ | i
  · simp
  · cases xs with
    | nil => simp
    | cons x xs => simp
  · cases h : xs[i + 1]? <;> simp [h, add_assoc]

private def trinomRow (c : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | ℓ + 1 => stepRow c (trinomRow c ℓ)

private lemma trinomCoeff_eq_trinomRow (c ℓ : ℕ) (k : ℤ) :
    trinomCoeff c ℓ k = if 0 ≤ k then (trinomRow c ℓ).getD k.toNat 0 else 0 := by
  induction ℓ generalizing k with
  | zero =>
    rw [trinomCoeff_zero_ell, trinomRow]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk]
      cases hto : k.toNat with
      | zero => simp [show k = 0 by omega]
      | succ n => simp [show k ≠ 0 by omega]
    · rw [ite_eq_right (by omega : k ≠ 0), ite_eq_right hk]
  | succ ℓ ih =>
    rw [trinomCoeff_succ, trinomRow]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, getD_stepRow, ih k, ite_eq_left hk]
      by_cases hk1 : 1 ≤ k
      · rw [ite_eq_left (by omega : 1 ≤ k.toNat), ih (k - 1),
          ite_eq_left (by omega : 0 ≤ k - 1), show (k - 1).toNat = k.toNat - 1 by omega]
        by_cases hk2 : 2 ≤ k
        · rw [ite_eq_left (by omega : 2 ≤ k.toNat), ih (k - 2),
            ite_eq_left (by omega : 0 ≤ k - 2), show (k - 2).toNat = k.toNat - 2 by omega]
        · rw [ite_eq_right (by omega : ¬ 2 ≤ k.toNat), ih (k - 2),
            ite_eq_right (by omega : ¬ 0 ≤ k - 2), add_zero]
      · rw [ite_eq_right (by omega : ¬ 1 ≤ k.toNat), ite_eq_right (by omega : ¬ 2 ≤ k.toNat),
          ih (k - 1), ite_eq_right (by omega : ¬ 0 ≤ k - 1),
          ih (k - 2), ite_eq_right (by omega : ¬ 0 ≤ k - 2)]
        ring
    · rw [ite_eq_right hk, ih k, ite_eq_right hk, ih (k - 1),
        ite_eq_right (by omega : ¬ 0 ≤ k - 1), ih (k - 2),
        ite_eq_right (by omega : ¬ 0 ≤ k - 2)]
      ring

private def lastTableDP (ℓ : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k ∧ k ≤ ℓ then
    (trinomRow 1 ℓ).getD k.toNat 0 -
      (if 1 ≤ k then (trinomRow 1 ℓ).getD (k - 1).toNat 0 else 0)
  else 0

private lemma lastTable_eq_dp (ℓ : ℕ) (k : ℤ) : lastTable ℓ k = lastTableDP ℓ k := by
  rw [lastTable_def, lastTableDP]
  split_ifs with h hk1
  · rw [lastEntry_def, trinomDiff_def, trinomCoeff_eq_trinomRow, trinomCoeff_eq_trinomRow,
      ite_eq_left h.1, ite_eq_left (by omega : 0 ≤ k - 1)]
  · rw [lastEntry_def, trinomDiff_def, trinomCoeff_eq_trinomRow, trinomCoeff_eq_trinomRow,
      ite_eq_left h.1, ite_eq_right (by omega : ¬ 0 ≤ k - 1)]
  · rfl

/-- Exact values of `lastTable ℓ k` for $0 \le k \le \ell \le 9$ (`example:tab_last`, Table 1). -/
theorem example_tab_last :
    (List.range 10).map (fun ℓ ↦ (List.range (ℓ + 1)).map (fun k ↦ lastTable ℓ k)) =
      [ [1], [1, 0], [1, 1, 1], [1, 2, 3, 1], [1, 3, 6, 6, 3], [1, 4, 10, 15, 15, 6],
        [1, 5, 15, 29, 40, 36, 15], [1, 6, 21, 49, 84, 105, 91, 36],
        [1, 7, 28, 76, 154, 238, 280, 232, 91],
        [1, 8, 36, 111, 258, 468, 672, 750, 603, 232] ] := by
  simp_rw [lastTable_eq_dp]; decide

/-! ### Mediant inequalities (`lem:ineq` and `lem:frac:3`) -/

private lemma mediant_between {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c d : K} (hc : 0 < c) (hd : 0 < d) :
    min (a / c) (b / d) ≤ (a + b) / (c + d) ∧ (a + b) / (c + d) ≤ max (a / c) (b / d) := by
  have hcd : 0 < c + d := add_pos hc hd
  constructor
  · by_cases h : a / c ≤ b / d
    · rw [min_eq_left h, div_le_div_iff₀ hc hcd]
      have h' := (div_le_div_iff₀ hc hd).mp h; linarith
    · have h' := le_of_not_ge h
      rw [min_eq_right h', div_le_div_iff₀ hd hcd]
      have h'' := (div_le_div_iff₀ hd hc).mp h'; linarith
  · by_cases h : a / c ≤ b / d
    · rw [max_eq_right h, div_le_div_iff₀ hcd hd]
      have h' := (div_le_div_iff₀ hc hd).mp h; linarith
    · have h' := le_of_not_ge h
      rw [max_eq_left h', div_le_div_iff₀ hcd hc]
      have h'' := (div_le_div_iff₀ hd hc).mp h'; linarith

/-- Mediant inequality (`lem:ineq`, `draft.tex:622-627`) over `ℝ`. -/
theorem lem_ineq {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    min (a / c) (b / d) ≤ (a + b) / (c + d) ∧ (a + b) / (c + d) ≤ max (a / c) (b / d) :=
  mediant_between hc hd

/-- Three-term mediant inequality (`lem:frac:3`, `TwoRow.tex:68-75`) over `ℚ`. -/
theorem lem_frac_3_rat {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℚ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
    (h₁₂ : a₁ / b₁ ≤ a₂ / b₂) (h₂₃ : a₂ / b₂ ≤ a₃ / b₃) (h₃₄ : a₃ / b₃ ≤ a₄ / b₄) :
    (a₁ + a₂ + a₃) / (b₁ + b₂ + b₃) ≤ (a₂ + a₃ + a₄) / (b₂ + b₃ + b₄) := by
  have hm := mediant_between (a := a₂) (b := a₃) hb₂ hb₃
  rw [min_eq_left h₂₃, max_eq_right h₂₃] at hm
  have hb₂₃ : 0 < b₂ + b₃ := add_pos hb₂ hb₃
  have hL := (mediant_between (a := a₁) (b := a₂ + a₃) hb₁ hb₂₃).2
  rw [max_eq_right (le_trans h₁₂ hm.1)] at hL
  have hR := (mediant_between (a := a₂ + a₃) (b := a₄) hb₂₃ hb₄).1
  rw [min_eq_left (le_trans hm.2 h₃₄)] at hR
  simpa [add_assoc] using le_trans hL hR

/-- Three-term mediant inequality (`lem:frac:3`, `TwoRow.tex:68-75`) for integers. -/
theorem lem_frac_3 {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
    (h₁₂ : (a₁ : ℚ) / b₁ ≤ (a₂ : ℚ) / b₂) (h₂₃ : (a₂ : ℚ) / b₂ ≤ (a₃ : ℚ) / b₃)
    (h₃₄ : (a₃ : ℚ) / b₃ ≤ (a₄ : ℚ) / b₄) :
    ((a₁ + a₂ + a₃ : ℤ) : ℚ) / (b₁ + b₂ + b₃ : ℤ) ≤
      ((a₂ + a₃ + a₄ : ℤ) : ℚ) / (b₂ + b₃ + b₄ : ℤ) := by
  push_cast
  exact lem_frac_3_rat (by exact_mod_cast hb₁) (by exact_mod_cast hb₂)
    (by exact_mod_cast hb₃) (by exact_mod_cast hb₄) h₁₂ h₂₃ h₃₄

/-! ### Differential recurrence, step identity, and central ratio bounds -/

private lemma poly_mul_deriv_pow (P : ℤ[X]) (ℓ : ℕ) :
    P * Polynomial.derivative (P ^ ℓ) =
      Polynomial.C (ℓ : ℤ) * Polynomial.derivative P * P ^ ℓ := by
  cases ℓ with
  | zero => simp
  | succ ℓ => rw [Polynomial.derivative_pow_succ]; push_cast; ring

/-- Differential recurrence for generalized trinomial coefficients:
$(k + 1) p_{\ell, k+1}(c) = c (\ell - k) p_{\ell, k}(c) + (2\ell - k + 1) p_{\ell, k-1}(c)$. -/
theorem trinom_deriv_rec (c ℓ k : ℕ) :
    ((k : ℤ) + 1) * trinomCoeff c ℓ (k + 1) =
      (c : ℤ) * ((ℓ : ℤ) - k) * trinomCoeff c ℓ k +
        (2 * (ℓ : ℤ) - k + 1) * trinomCoeff c ℓ (k - 1) := by
  set P : ℤ[X] := 1 + (c : ℤ) • Polynomial.X + Polynomial.X ^ 2
  have hderivP : Polynomial.derivative P = Polynomial.C (c : ℤ) + 2 * Polynomial.X := by
    dsimp [P]
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_smul, Polynomial.derivative_X, Polynomial.derivative_X_pow]
    simp
  have hpoly : P * Polynomial.derivative (P ^ ℓ) =
      Polynomial.C (ℓ : ℤ) * (Polynomial.C (c : ℤ) + 2 * Polynomial.X) * P ^ ℓ := by
    rw [poly_mul_deriv_pow, hderivP]
  have hcoeff := congr_arg (fun q : ℤ[X] ↦ q.coeff k) hpoly
  have hc0 : (Polynomial.derivative (P ^ ℓ)).coeff k =
      ((k : ℤ) + 1) * trinomCoeff c ℓ (k + 1) := by
    rw [Polynomial.coeff_derivative, trinomCoeff_of_nonneg (by positivity),
      show ((k : ℤ) + 1).toNat = k + 1 by omega]
    ring
  have hc1 : (if 1 ≤ k then (c : ℤ) * (Polynomial.derivative (P ^ ℓ)).coeff (k - 1) else 0) =
      if 1 ≤ k then (c : ℤ) * (k : ℤ) * trinomCoeff c ℓ k else 0 := by
    split_ifs with h1
    · rw [Polynomial.coeff_derivative, Nat.sub_add_cancel h1,
        trinomCoeff_of_nonneg (by positivity), Int.toNat_natCast]
      push_cast [h1]; ring
    · rfl
  have hc2 : (if 2 ≤ k then (Polynomial.derivative (P ^ ℓ)).coeff (k - 2) else 0) =
      if 2 ≤ k then ((k : ℤ) - 1) * trinomCoeff c ℓ (k - 1) else 0 := by
    split_ifs with h2
    · have hpt : (P ^ ℓ).coeff (k - 1) = trinomCoeff c ℓ ((k : ℤ) - 1) := by
        rw [trinomCoeff_of_nonneg (by omega : 0 ≤ (k : ℤ) - 1),
          show ((k : ℤ) - 1).toNat = k - 1 by omega]
      rw [Polynomial.coeff_derivative, show k - 2 + 1 = k - 1 by omega, hpt]
      push_cast [show 2 ≤ k by omega]
      ring
    · rfl
  have hlhs : (P * Polynomial.derivative (P ^ ℓ)).coeff k =
      ((k : ℤ) + 1) * trinomCoeff c ℓ (k + 1) +
        (if 1 ≤ k then (c : ℤ) * (k : ℤ) * trinomCoeff c ℓ k else 0) +
        (if 2 ≤ k then ((k : ℤ) - 1) * trinomCoeff c ℓ (k - 1) else 0) := by
    rw [mul_comm P _, coeff_mul_trinomBase, hc0, hc1, hc2]
  have hrhs : (Polynomial.C (ℓ : ℤ) * (Polynomial.C (c : ℤ) + 2 * Polynomial.X) * P ^ ℓ).coeff k =
      (c : ℤ) * (ℓ : ℤ) * trinomCoeff c ℓ k +
        (if 1 ≤ k then 2 * (ℓ : ℤ) * trinomCoeff c ℓ (k - 1) else 0) := by
    have hr : Polynomial.C (ℓ : ℤ) * (Polynomial.C (c : ℤ) + 2 * Polynomial.X) * P ^ ℓ =
        Polynomial.C ((c : ℤ) * ℓ) * P ^ ℓ +
          Polynomial.C (2 * (ℓ : ℤ)) * (P ^ ℓ * Polynomial.X ^ 1) := by
      simp only [Polynomial.C_mul, Polynomial.C_ofNat]; ring
    rw [hr, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X_pow', trinomCoeff_of_nonneg (by positivity : (0 : ℤ) ≤ k),
      Int.toNat_natCast]
    split_ifs with h1
    · rw [trinomCoeff_of_nonneg (by omega : 0 ≤ (k : ℤ) - 1),
        show ((k : ℤ) - 1).toNat = k - 1 by omega]
    · rfl
  rw [hlhs, hrhs] at hcoeff
  rcases k with _ | _ | k
  · simp
  · simp only [le_refl, ite_true, show ¬ (2 : ℕ) ≤ 1 by omega, ite_false, add_zero] at hcoeff
    push_cast at hcoeff ⊢; linarith
  · have h1 : 1 ≤ k + 2 := by omega
    have h2 : 2 ≤ k + 2 := by omega
    simp only [h1, h2, ite_true] at hcoeff
    linarith

/-- Step identity eliminating $p_{\ell,k-2}$:
$(2\ell - k + 2) p_{\ell+1, k}(c) = (\ell + 1) (2 p_{\ell, k}(c) + c p_{\ell, k-1}(c))$. -/
theorem trinom_step_identity (c ℓ k : ℕ) :
    (2 * (ℓ : ℤ) - k + 2) * trinomCoeff c (ℓ + 1) k =
      ((ℓ : ℤ) + 1) * (2 * trinomCoeff c ℓ k + (c : ℤ) * trinomCoeff c ℓ (k - 1)) := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, sub_zero, trinomCoeff_zero_right, trinomCoeff_zero_right,
      show (0 : ℤ) - 1 = -1 by ring, trinomCoeff_of_neg (by omega)]
    ring
  | succ m =>
    have hsucc := trinomCoeff_succ c ℓ ((m + 1 : ℕ) : ℤ)
    have hderiv := trinom_deriv_rec c ℓ m
    push_cast at hsucc hderiv ⊢
    rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 - 2 = m - 1 by ring] at hsucc
    rw [show (m : ℤ) + 1 - 1 = m by ring]
    nlinarith

private lemma pCoeff_central_step (k : ℕ) :
    pCoeff (k + 1) (k + 1 : ℕ) = pCoeff k k + 2 * pCoeff k ((k : ℤ) - 1) ∧
      ((k : ℤ) + 2) * pCoeff (k + 1) k =
        ((k : ℤ) + 1) * (2 * pCoeff k k + pCoeff k ((k : ℤ) - 1)) := by
  constructor
  · have hsucc := trinomCoeff_succ 1 k ((k + 1 : ℕ) : ℤ)
    have hsym : trinomCoeff 1 k ((k + 1 : ℕ) : ℤ) = trinomCoeff 1 k ((k : ℤ) - 1) := by
      have := (trinomCoeff_symm 1 k ((k + 1 : ℕ) : ℤ)).symm
      rwa [show 2 * (k : ℤ) - ((k + 1 : ℕ) : ℤ) = (k : ℤ) - 1 by push_cast; ring] at this
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by push_cast; ring, hsym,
      Nat.cast_one, one_mul] at hsucc
    simp only [pCoeff_def]; linarith
  · have h := trinom_step_identity 1 k k
    rw [show 2 * (k : ℤ) - (k : ℤ) + 2 = (k : ℤ) + 2 by ring, Nat.cast_one, one_mul] at h
    simpa [pCoeff_def] using h

private lemma pCoeff_deriv_top (m : ℕ) (hm : 1 ≤ m) :
    (m : ℤ) * pCoeff m m = pCoeff m ((m : ℤ) - 1) + ((m : ℤ) + 2) * pCoeff m ((m : ℤ) - 2) := by
  have h := trinom_deriv_rec 1 m (m - 1)
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [hm1, show (m : ℤ) - 1 + 1 = m by ring, show (m : ℤ) - ((m : ℤ) - 1) = 1 by ring,
    show 2 * (m : ℤ) - ((m : ℤ) - 1) + 1 = (m : ℤ) + 2 by ring,
    show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring, Nat.cast_one, one_mul, one_mul] at h
  simpa [pCoeff_def] using h

private lemma broad_ratio_int (m : ℕ) (hm : 3 ≤ m) :
    (4 * (m : ℤ) + 9) * pCoeff m ((m : ℤ) - 1) ≤ (4 * (m : ℤ) + 6) * pCoeff m m ∧
      4 * (m : ℤ) * pCoeff m m ≤ (4 * (m : ℤ) + 3) * pCoeff m ((m : ℤ) - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
  clear hm
  induction d with
  | zero =>
    have hp3 : pCoeff 3 3 = 7 := by
      rw [pCoeff_def, trinomCoeff_eq_trinomRow, ite_eq_left (by omega : (0 : ℤ) ≤ 3)]; decide
    have hp2 : pCoeff 3 2 = 6 := by
      rw [pCoeff_def, trinomCoeff_eq_trinomRow, ite_eq_left (by omega : (0 : ℤ) ≤ 2)]; decide
    simp [hp3, hp2]
  | succ d ih =>
    set k : ℕ := d + 3
    have ⟨hp_top, hp_bot⟩ := pCoeff_central_step k
    have hpm1 : 0 ≤ pCoeff k ((k : ℤ) - 1) := trinomCoeff_nonneg 1 k ((k : ℤ) - 1)
    have hlo_sc : 0 ≤ (4 * ((k + 1 : ℕ) : ℤ) + 6) * pCoeff (k + 1) (k + 1 : ℕ) -
        (4 * ((k + 1 : ℕ) : ℤ) + 9) * pCoeff (k + 1) k := by
      have hid : 2 * (k : ℤ) * ((4 * ((k + 1 : ℕ) : ℤ) + 6) * pCoeff (k + 1) (k + 1 : ℕ) -
            (4 * ((k + 1 : ℕ) : ℤ) + 9) * pCoeff (k + 1) k) * ((k : ℤ) + 2) =
          (2 * (k : ℤ) ^ 2 + 8 * k + 3) *
              ((4 * k + 3) * pCoeff k ((k : ℤ) - 1) - 4 * k * pCoeff k k) +
            9 * (2 * (k : ℤ) - 1) * pCoeff k ((k : ℤ) - 1) := by
        push_cast
        calc
          2 * (k : ℤ) * ((4 * (k + 1) + 6) * pCoeff (k + 1) ↑(k + 1) -
              (4 * (k + 1) + 9) * pCoeff (k + 1) k) * (k + 2)
              = 2 * (k : ℤ) * ((4 * (k + 1) + 6) * (k + 2) * (pCoeff k k + 2 * pCoeff k (k - 1)) -
                  (4 * (k + 1) + 9) * (((k : ℤ) + 2) * pCoeff (k + 1) k)) := by
                rw [hp_top]; ring
          _ = 2 * (k : ℤ) * ((4 * (k + 1) + 6) * (k + 2) * (pCoeff k k + 2 * pCoeff k (k - 1)) -
                  (4 * (k + 1) + 9) * (((k : ℤ) + 1) * (2 * pCoeff k k + pCoeff k (k - 1)))) := by
                rw [hp_bot]
          _ = _ := by ring
      have ha : 0 ≤ 2 * (k : ℤ) ^ 2 + 8 * k + 3 := by positivity
      have hb : 0 ≤ (4 * (k : ℤ) + 3) * pCoeff k ((k : ℤ) - 1) - 4 * k * pCoeff k k := by
        linarith [ih.2]
      have hpos : 0 < 2 * (k : ℤ) * ((k : ℤ) + 2) := by positivity
      nlinarith [mul_nonneg ha hb, mul_nonneg (by omega : 0 ≤ 9 * (2 * (k : ℤ) - 1)) hpm1]
    have hhi_sc : 0 ≤ (4 * ((k + 1 : ℕ) : ℤ) + 3) * pCoeff (k + 1) k -
        4 * ((k + 1 : ℕ) : ℤ) * pCoeff (k + 1) (k + 1 : ℕ) := by
      have hid : ((k : ℤ) + 2) * ((4 * ((k + 1 : ℕ) : ℤ) + 3) * pCoeff (k + 1) k -
            4 * ((k + 1 : ℕ) : ℤ) * pCoeff (k + 1) (k + 1 : ℕ)) =
          ((k : ℤ) + 1) * ((4 * k + 6) * pCoeff k k - (4 * k + 9) * pCoeff k ((k : ℤ) - 1)) := by
        push_cast
        calc
          ((k : ℤ) + 2) * ((4 * (k + 1) + 3) * pCoeff (k + 1) k -
              4 * (k + 1) * pCoeff (k + 1) ↑(k + 1))
              = (4 * (k + 1) + 3) * (((k : ℤ) + 2) * pCoeff (k + 1) k) -
                  4 * (k + 1) * (k + 2) * pCoeff (k + 1) ↑(k + 1) := by ring
          _ = (4 * (k + 1) + 3) * (((k : ℤ) + 1) * (2 * pCoeff k k + pCoeff k (k - 1))) -
                  4 * (k + 1) * (k + 2) * (pCoeff k k + 2 * pCoeff k (k - 1)) := by
                rw [hp_bot, hp_top]
          _ = _ := by ring
      have hb : 0 ≤ (4 * (k : ℤ) + 6) * pCoeff k k - (4 * k + 9) * pCoeff k ((k : ℤ) - 1) := by
        linarith [ih.1]
      have hpos : 0 < (k : ℤ) + 2 := by positivity
      nlinarith [mul_nonneg (by positivity : 0 ≤ (k : ℤ) + 1) hb]
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring]
    constructor <;> linarith

/-- Central trinomial ratio bounds for $m \ge 3$:
$1 + \frac{3}{4m + 6} \le \frac{p_{m,m}}{p_{m,m-1}} \le 1 + \frac{3}{4m}$. -/
theorem pCoeff_central_ratio_bounds {m : ℕ} (hm : 3 ≤ m) :
    1 + 3 / (4 * (m : ℚ) + 6) ≤ (pCoeff m m : ℚ) / (pCoeff m ((m : ℤ) - 1) : ℚ) ∧
      (pCoeff m m : ℚ) / (pCoeff m ((m : ℤ) - 1) : ℚ) ≤ 1 + 3 / (4 * (m : ℚ)) := by
  have hint := broad_ratio_int m hm
  have hpos : (0 : ℤ) < pCoeff m ((m : ℤ) - 1) := by
    rw [pCoeff_def]; exact trinomCoeff_pos le_rfl (by omega) (by omega)
  have hposq : (0 : ℚ) < (pCoeff m ((m : ℤ) - 1) : ℚ) := by exact_mod_cast hpos
  have h1 : (4 * (m : ℚ) + 9) * (pCoeff m ((m : ℤ) - 1) : ℚ) ≤
      (4 * (m : ℚ) + 6) * (pCoeff m m : ℚ) := by exact_mod_cast hint.1
  have h2 : 4 * (m : ℚ) * (pCoeff m m : ℚ) ≤
      (4 * (m : ℚ) + 3) * (pCoeff m ((m : ℤ) - 1) : ℚ) := by exact_mod_cast hint.2
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  constructor
  · rw [show (1 : ℚ) + 3 / (4 * m + 6) = (4 * m + 9) / (4 * m + 6) by field_simp; ring]
    exact (div_le_div_iff₀ (by positivity) hposq).mpr (by linarith)
  · rw [show (1 : ℚ) + 3 / (4 * m) = (4 * m + 3) / (4 * m) by field_simp]
    exact (div_le_div_iff₀ hposq (by positivity)).mpr (by linarith)

private lemma tight_ratio_int (m : ℕ) (hm : 9 ≤ m) :
    (8 * (m : ℤ) ^ 2 + 9 * m + 2) * pCoeff m ((m : ℤ) - 1) ≤
        (8 * (m : ℤ) ^ 2 + 3 * m + 2) * pCoeff m m ∧
      (8 * (m : ℤ) + 3) * pCoeff m m ≤ (8 * (m : ℤ) + 9) * pCoeff m ((m : ℤ) - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 9 := ⟨m - 9, by omega⟩
  clear hm
  induction d with
  | zero =>
    have hp9 : pCoeff 9 9 = 3139 := by
      rw [pCoeff_def, trinomCoeff_eq_trinomRow, ite_eq_left (by omega : (0 : ℤ) ≤ 9)]; decide
    have hp8 : pCoeff 9 8 = 2907 := by
      rw [pCoeff_def, trinomCoeff_eq_trinomRow, ite_eq_left (by omega : (0 : ℤ) ≤ 8)]; decide
    simp [hp9, hp8]
  | succ d ih =>
    set k : ℕ := d + 9
    have ⟨hp_top, hp_bot⟩ := pCoeff_central_step k
    have hpm1 : 0 ≤ pCoeff k ((k : ℤ) - 1) := trinomCoeff_nonneg 1 k ((k : ℤ) - 1)
    have hlo_sc : 0 ≤ (8 * ((k + 1 : ℕ) : ℤ) ^ 2 + 3 * ((k + 1 : ℕ) : ℤ) + 2) *
          pCoeff (k + 1) (k + 1 : ℕ) -
        (8 * ((k + 1 : ℕ) : ℤ) ^ 2 + 9 * ((k + 1 : ℕ) : ℤ) + 2) * pCoeff (k + 1) k := by
      have hid : (8 * (k : ℤ) + 3) * ((k : ℤ) + 2) *
            ((8 * ((k + 1 : ℕ) : ℤ) ^ 2 + 3 * ((k + 1 : ℕ) : ℤ) + 2) * pCoeff (k + 1) (k + 1 : ℕ) -
              (8 * ((k + 1 : ℕ) : ℤ) ^ 2 + 9 * ((k + 1 : ℕ) : ℤ) + 2) * pCoeff (k + 1) k) =
          (8 * (k : ℤ) ^ 3 + 31 * k ^ 2 + 37 * k + 12) *
              ((8 * k + 9) * pCoeff k ((k : ℤ) - 1) - (8 * k + 3) * pCoeff k k) +
            9 * (k - 1) * pCoeff k ((k : ℤ) - 1) := by
        push_cast
        have h3 : (8 * ((k : ℤ) + 1) ^ 2 + 9 * (k + 1) + 2) * ((k : ℤ) + 2) * pCoeff (k + 1) k =
            (8 * (k : ℤ) ^ 2 + 25 * k + 19) * (((k : ℤ) + 2) * pCoeff (k + 1) k) := by ring
        calc
          (8 * (k : ℤ) + 3) * (k + 2) *
              ((8 * (k + 1) ^ 2 + 3 * (k + 1) + 2) * pCoeff (k + 1) ↑(k + 1) -
                (8 * (k + 1) ^ 2 + 9 * (k + 1) + 2) * pCoeff (k + 1) k)
              = (8 * (k : ℤ) + 3) * ((8 * (k + 1) ^ 2 + 3 * (k + 1) + 2) * (k + 2) *
                  (pCoeff k k + 2 * pCoeff k (k - 1)) -
                  (8 * (k + 1) ^ 2 + 9 * (k + 1) + 2) * ((k : ℤ) + 2) * pCoeff (k + 1) k) := by
                rw [hp_top]; ring
          _ = (8 * (k : ℤ) + 3) * ((8 * (k + 1) ^ 2 + 3 * (k + 1) + 2) * (k + 2) *
                  (pCoeff k k + 2 * pCoeff k (k - 1)) -
                  (8 * (k : ℤ) ^ 2 + 25 * k + 19) *
                    (((k : ℤ) + 1) * (2 * pCoeff k k + pCoeff k (k - 1)))) := by rw [h3, hp_bot]
          _ = _ := by ring
      have ha : 0 ≤ 8 * (k : ℤ) ^ 3 + 31 * k ^ 2 + 37 * k + 12 := by positivity
      have hb : 0 ≤ (8 * (k : ℤ) + 9) * pCoeff k ((k : ℤ) - 1) - (8 * k + 3) * pCoeff k k := by
        linarith [ih.2]
      have hpos : 0 < (8 * (k : ℤ) + 3) * ((k : ℤ) + 2) := by positivity
      nlinarith [mul_nonneg ha hb, mul_nonneg (by omega : 0 ≤ 9 * ((k : ℤ) - 1)) hpm1]
    have hhi_sc : 0 ≤ (8 * ((k + 1 : ℕ) : ℤ) + 9) * pCoeff (k + 1) k -
        (8 * ((k + 1 : ℕ) : ℤ) + 3) * pCoeff (k + 1) (k + 1 : ℕ) := by
      have hid : (8 * (k : ℤ) ^ 2 + 3 * k + 2) * ((k : ℤ) + 2) *
            ((8 * ((k + 1 : ℕ) : ℤ) + 9) * pCoeff (k + 1) k -
              (8 * ((k + 1 : ℕ) : ℤ) + 3) * pCoeff (k + 1) (k + 1 : ℕ)) =
          (8 * (k : ℤ) ^ 2 + 23 * k + 12) *
              ((8 * k ^ 2 + 3 * k + 2) * pCoeff k k -
                (8 * k ^ 2 + 9 * k + 2) * pCoeff k ((k : ℤ) - 1)) +
            15 * (k - 2) * pCoeff k ((k : ℤ) - 1) := by
        push_cast
        calc
          (8 * (k : ℤ) ^ 2 + 3 * k + 2) * (k + 2) *
              ((8 * (k + 1) + 9) * pCoeff (k + 1) k -
                (8 * (k + 1) + 3) * pCoeff (k + 1) ↑(k + 1))
              = (8 * (k : ℤ) ^ 2 + 3 * k + 2) *
                  ((8 * (k + 1) + 9) * (((k : ℤ) + 2) * pCoeff (k + 1) k) -
                  (8 * (k + 1) + 3) * (k + 2) * (pCoeff k k + 2 * pCoeff k (k - 1))) := by
                rw [hp_top]; ring
          _ = (8 * (k : ℤ) ^ 2 + 3 * k + 2) *
                  ((8 * (k + 1) + 9) * (((k : ℤ) + 1) * (2 * pCoeff k k + pCoeff k (k - 1))) -
                    (8 * (k + 1) + 3) * (k + 2) * (pCoeff k k + 2 * pCoeff k (k - 1))) := by
                rw [hp_bot]
          _ = _ := by ring
      have ha : 0 ≤ 8 * (k : ℤ) ^ 2 + 23 * k + 12 := by positivity
      have hb : 0 ≤ (8 * (k : ℤ) ^ 2 + 3 * k + 2) * pCoeff k k -
          (8 * k ^ 2 + 9 * k + 2) * pCoeff k ((k : ℤ) - 1) := by linarith [ih.1]
      have hpos : 0 < (8 * (k : ℤ) ^ 2 + 3 * k + 2) * ((k : ℤ) + 2) := by positivity
      nlinarith [mul_nonneg ha hb, mul_nonneg (by omega : 0 ≤ 15 * ((k : ℤ) - 2)) hpm1]
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring]
    constructor <;> linarith

/-! ### `lem:ank:rec:2` (repaired: $\ell \ge 7$ and $\ell = 5$) and `cor:ank:rec` -/

private lemma lem_ank_rec_2_dp_check :
    ([5, 7, 8, 9].all fun ℓ ↦ (List.range ℓ).all fun k ↦
      decide (k = 0 ∨ lastTableDP ℓ (k + 1) * lastTableDP (ℓ - 1) (k - 1) ≤
        lastTableDP ℓ k * lastTableDP (ℓ - 1) k)) = true := by
  decide

private lemma lem_ank_rec_2_small {ℓ : ℕ} {k : ℤ} (hℓ : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 8 ∨ ℓ = 9)
    (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ - 1) :
    lastTable ℓ (k + 1) * lastTable (ℓ - 1) (k - 1) ≤
      lastTable ℓ k * lastTable (ℓ - 1) k := by
  have hmem : ℓ ∈ [5, 7, 8, 9] := by rcases hℓ with rfl | rfl | rfl | rfl <;> simp
  have hrow := List.all_eq_true.mp lem_ank_rec_2_dp_check ℓ hmem
  have hcell := of_decide_eq_true (List.all_eq_true.mp hrow k.toNat (List.mem_range.mpr (by omega)))
  rcases hcell with h0 | hle
  · omega
  · rw [Int.toNat_of_nonneg (by omega)] at hle; simpa [lastTable_eq_dp] using hle

private lemma lem_ank_rec_2_k_one {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    lastTable ℓ 2 * lastTable (ℓ - 1) 0 ≤ lastTable ℓ 1 * lastTable (ℓ - 1) 1 := by
  have h0 : lastTable (ℓ - 1) 0 = 1 := by
    rw [lastTable_of_mem le_rfl (by positivity), lastEntry_def, trinomDiff_def,
      trinomCoeff_zero_right, trinomCoeff_of_neg (by omega), sub_zero]
  have h1 : lastTable ℓ 1 = (ℓ : ℤ) - 1 := by
    rw [lastTable_of_mem (by omega) (by exact_mod_cast (by omega : 1 ≤ ℓ)), lastEntry_def,
      trinomDiff_def, trinomCoeff_one_right, show (1 : ℤ) - 1 = 0 by ring,
      trinomCoeff_zero_right, Nat.cast_one, one_mul]
  have h1' : lastTable (ℓ - 1) 1 = ((ℓ - 1 : ℕ) : ℤ) - 1 := by
    rw [lastTable_of_mem (by omega) (by exact_mod_cast (by omega : 1 ≤ ℓ - 1)), lastEntry_def,
      trinomDiff_def, trinomCoeff_one_right, show (1 : ℤ) - 1 = 0 by ring,
      trinomCoeff_zero_right, Nat.cast_one, one_mul]
  have h2 : 2 * lastTable ℓ 2 = (ℓ : ℤ) * ((ℓ : ℤ) - 1) := by
    rw [lastTable_of_mem (by omega) (by exact_mod_cast (by omega : 2 ≤ ℓ)), lastEntry_def,
      trinomDiff_def, mul_sub, trinomCoeff_two_right 1 ℓ, show (2 : ℤ) - 1 = 1 by ring,
      trinomCoeff_one_right]
    ring
  rw [h0, h1, h1', mul_one, show ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 by omega]
  nlinarith

private lemma lem_ank_rec_2_boundary {m : ℕ} (hm : 9 ≤ m) :
    lastTable (m + 1) ((m : ℤ) + 1) * lastTable m ((m : ℤ) - 1) ≤
      lastTable (m + 1) m * lastTable m m := by
  have hself : lastTable (m + 1) ((m : ℤ) + 1) = lastTable m ((m : ℤ) - 1) := by
    have h := lastTable_self (ℓ := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    simpa [show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring] using h
  rw [hself]
  have hderiv := pCoeff_deriv_top m (by omega)
  have hstep1 := (pCoeff_central_step m).2
  have hstep2 : ((m : ℤ) + 3) * pCoeff (m + 1) ((m : ℤ) - 1) =
      ((m : ℤ) + 1) * (2 * pCoeff m ((m : ℤ) - 1) + pCoeff m ((m : ℤ) - 2)) := by
    have h := trinom_step_identity 1 m (m - 1)
    rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega] at h
    rw [show 2 * (m : ℤ) - ((m : ℤ) - 1) + 2 = (m : ℤ) + 3 by ring,
      show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring, Nat.cast_one, one_mul] at h
    simpa [pCoeff_def] using h
  have hl_mm : lastTable m m = pCoeff m m - pCoeff m ((m : ℤ) - 1) := by
    rw [lastTable_of_mem (by omega) le_rfl, lastEntry_def, trinomDiff_def, pCoeff_def, pCoeff_def]
  have hl_mm1 : lastTable m ((m : ℤ) - 1) = pCoeff m ((m : ℤ) - 1) - pCoeff m ((m : ℤ) - 2) := by
    rw [lastTable_of_mem (by omega) (by omega), lastEntry_def, trinomDiff_def,
      pCoeff_def, pCoeff_def]
    ring_nf
  have hl_m1m : lastTable (m + 1) m = pCoeff (m + 1) m - pCoeff (m + 1) ((m : ℤ) - 1) := by
    rw [lastTable_of_mem (by omega) (by omega), lastEntry_def, trinomDiff_def,
      pCoeff_def, pCoeff_def]
  set pm := pCoeff m m
  set pm1 := pCoeff m ((m : ℤ) - 1)
  set pm2 := pCoeff m ((m : ℤ) - 2)
  set T_lo : ℤ := (8 * (m : ℤ) ^ 2 + 3 * m + 2) * pm - (8 * (m : ℤ) ^ 2 + 9 * m + 2) * pm1
  have hT_lo : 0 ≤ T_lo := by have := (tight_ratio_int m hm).1; dsimp [T_lo]; linarith
  have hpm1_nn : 0 ≤ pm1 := trinomCoeff_nonneg 1 m ((m : ℤ) - 1)
  have hpm2_sc : ((m : ℤ) + 2) * pm2 = m * pm - pm1 := by linarith
  have hl1_sc : ((m : ℤ) + 2) * lastTable m ((m : ℤ) - 1) = ((m : ℤ) + 3) * pm1 - m * pm := by
    rw [hl_mm1]
    linarith [show ((m : ℤ) + 2) * (pm1 - pm2) = ((m : ℤ) + 2) * pm1 - ((m : ℤ) + 2) * pm2 by ring]
  have hl2_sc : ((m : ℤ) + 2) * ((m : ℤ) + 3) * lastTable (m + 1) m =
      ((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * pm + pm1)) -
        ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * pm1 + (m * pm - pm1)) := by
    rw [hl_m1m]
    calc
      ((m : ℤ) + 2) * ((m : ℤ) + 3) * (pCoeff (m + 1) m - pCoeff (m + 1) ((m : ℤ) - 1))
          = ((m : ℤ) + 3) * (((m : ℤ) + 2) * pCoeff (m + 1) m) -
              ((m : ℤ) + 2) * (((m : ℤ) + 3) * pCoeff (m + 1) ((m : ℤ) - 1)) := by ring
      _ = ((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * pm + pm1)) -
              ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * pm1 + ((m : ℤ) + 2) * pm2) := by
            rw [hstep1, hstep2]; ring
      _ = _ := by rw [hpm2_sc]
  have hdiff_sc : ((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3) *
        (lastTable (m + 1) m * lastTable m m -
          lastTable m ((m : ℤ) - 1) * lastTable m ((m : ℤ) - 1)) =
      ((m : ℤ) + 2) * (pm - pm1) *
          (((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * pm + pm1)) -
            ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * pm1 + (m * pm - pm1))) -
        ((m : ℤ) + 3) * (((m : ℤ) + 3) * pm1 - m * pm) ^ 2 := by
    calc
      ((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3) *
          (lastTable (m + 1) m * lastTable m m -
            lastTable m ((m : ℤ) - 1) * lastTable m ((m : ℤ) - 1))
          = ((m : ℤ) + 2) * lastTable m m *
              (((m : ℤ) + 2) * ((m : ℤ) + 3) * lastTable (m + 1) m) -
              ((m : ℤ) + 3) * (((m : ℤ) + 2) * lastTable m ((m : ℤ) - 1)) ^ 2 := by ring
      _ = _ := by rw [hl_mm, hl1_sc, hl2_sc]
  set D : ℤ := 8 * (m : ℤ) ^ 2 + 3 * m + 2
  have hD : 0 < D := by positivity
  have hpm_eq : D * pm = (8 * (m : ℤ) ^ 2 + 9 * m + 2) * pm1 + T_lo := by dsimp [D, T_lo]; ring
  have hpoly : D ^ 2 * (((m : ℤ) + 2) * (pm - pm1) *
        (((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * pm + pm1)) -
          ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * pm1 + (m * pm - pm1))) -
        ((m : ℤ) + 3) * (((m : ℤ) + 3) * pm1 - m * pm) ^ 2) =
      9 * pm1 ^ 2 * (47 * (m : ℤ) ^ 3 - 15 * m ^ 2 - 24 * m - 12) +
        12 * pm1 * T_lo * (8 * (m : ℤ) ^ 4 + 33 * m ^ 3 + 39 * m ^ 2 + 21 * m + 2) +
        2 * T_lo ^ 2 * (3 * (m : ℤ) ^ 2 + 10 * m + 6) := by
    calc
      D ^ 2 * (((m : ℤ) + 2) * (pm - pm1) *
          (((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * pm + pm1)) -
            ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * pm1 + (m * pm - pm1))) -
          ((m : ℤ) + 3) * (((m : ℤ) + 3) * pm1 - m * pm) ^ 2)
          = ((m : ℤ) + 2) * (D * pm - D * pm1) *
              (((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * (D * pm) + D * pm1)) -
                ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * (D * pm1) + (m * (D * pm) - D * pm1))) -
              ((m : ℤ) + 3) * (((m : ℤ) + 3) * (D * pm1) - m * (D * pm)) ^ 2 := by ring
      _ = ((m : ℤ) + 2) * ((8 * m ^ 2 + 9 * m + 2) * pm1 + T_lo - D * pm1) *
              (((m : ℤ) + 3) * (((m : ℤ) + 1) *
                  (2 * ((8 * m ^ 2 + 9 * m + 2) * pm1 + T_lo) + D * pm1)) -
                ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * (D * pm1) +
                  (m * ((8 * m ^ 2 + 9 * m + 2) * pm1 + T_lo) - D * pm1))) -
              ((m : ℤ) + 3) * (((m : ℤ) + 3) * (D * pm1) -
                m * ((8 * m ^ 2 + 9 * m + 2) * pm1 + T_lo)) ^ 2 := by rw [hpm_eq]
      _ = _ := by dsimp [D]; ring
  have hcubic : 0 ≤ 47 * (m : ℤ) ^ 3 - 15 * m ^ 2 - 24 * m - 12 := by
    have hm9 : (9 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith [sq_nonneg ((m : ℤ) - 9)]
  have hpoly_nn : 0 ≤ 9 * pm1 ^ 2 * (47 * (m : ℤ) ^ 3 - 15 * m ^ 2 - 24 * m - 12) +
      12 * pm1 * T_lo * (8 * (m : ℤ) ^ 4 + 33 * m ^ 3 + 39 * m ^ 2 + 21 * m + 2) +
      2 * T_lo ^ 2 * (3 * (m : ℤ) ^ 2 + 10 * m + 6) := by
    have h1 : 0 ≤ 9 * pm1 ^ 2 * (47 * (m : ℤ) ^ 3 - 15 * m ^ 2 - 24 * m - 12) :=
      mul_nonneg (by positivity) hcubic
    have h2 : 0 ≤ 12 * pm1 * T_lo * (8 * (m : ℤ) ^ 4 + 33 * m ^ 3 + 39 * m ^ 2 + 21 * m + 2) := by
      positivity
    have h3 : 0 ≤ 2 * T_lo ^ 2 * (3 * (m : ℤ) ^ 2 + 10 * m + 6) := by positivity
    linarith
  have hpos_fac : 0 < D ^ 2 * (((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3)) := by positivity
  have hmul : 0 ≤ D ^ 2 * (((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3)) *
      (lastTable (m + 1) m * lastTable m m -
        lastTable m ((m : ℤ) - 1) * lastTable m ((m : ℤ) - 1)) := by
    rw [mul_assoc, hdiff_sc, hpoly]; exact hpoly_nn
  by_contra hlt
  have hneg : D ^ 2 * (((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3)) *
      (lastTable (m + 1) m * lastTable m m -
        lastTable m ((m : ℤ) - 1) * lastTable m ((m : ℤ) - 1)) < 0 :=
    mul_neg_of_pos_of_neg hpos_fac (by linarith)
  linarith

/-- Cross-multiplied integer form of repaired `lem:ank:rec:2` for all $\ell \ge 7$ and
$1 \le k \le \ell - 1$. -/
theorem lem_ank_rec_2_repaired_int {ℓ : ℕ} {k : ℤ} (hℓ : 7 ≤ ℓ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ ℓ - 1) :
    lastTable ℓ (k + 1) * lastTable (ℓ - 1) (k - 1) ≤
      lastTable ℓ k * lastTable (ℓ - 1) k := by
  by_cases hsmall : ℓ = 7 ∨ ℓ = 8 ∨ ℓ = 9
  · exact lem_ank_rec_2_small (Or.inr hsmall) hk1 hk2
  · obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 9 := ⟨ℓ - 9, by omega⟩
    clear hℓ hsmall
    induction d generalizing k with
    | zero => exact lem_ank_rec_2_small (Or.inr (Or.inr (Or.inr rfl))) hk1 hk2
    | succ d ih =>
      set m : ℕ := d + 9
      have hm9 : 9 ≤ m := by omega
      rw [show d + 1 + 9 = m + 1 by omega] at hk2 ⊢
      rw [Nat.add_sub_cancel]
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring] at hk2
      by_cases hk_one : k = 1
      · subst hk_one; simpa using lem_ank_rec_2_k_one (by omega : 4 ≤ m + 1)
      · by_cases hk_top : k = m
        · subst hk_top; exact lem_ank_rec_2_boundary hm9
        · by_cases hk_two : k = 2
          · subst hk_two
            have hr1 := lastTable_recurrence_lt (ℓ := m + 1) (k := 3)
              (by omega) (by omega) (by omega)
            have hr2 := lastTable_recurrence_lt (ℓ := m) (k := 2) (by omega) (by omega) (by omega)
            have hr3 := lastTable_recurrence_lt (ℓ := m + 1) (k := 2)
              (by omega) (by omega) (by omega)
            have hr4 : lastTable m 1 = lastTable (m - 1) 1 + lastTable (m - 1) 0 := by
              have h := lastTable_recurrence_lt (ℓ := m) (k := 1) (by omega) (by omega) (by omega)
              have hz : lastTable (m - 1) (-1 : ℤ) = 0 := lastTable_of_not_mem (by omega)
              simpa [hz] using h
            have hb1 : (0 : ℚ) < lastTable (m - 1) 2 := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have hb2 : (0 : ℚ) < lastTable (m - 1) 1 := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have hb3 : (0 : ℚ) < lastTable (m - 1) 0 := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have hi12 : (lastTable m 3 : ℚ) / lastTable (m - 1) 2 ≤
                (lastTable m 2 : ℚ) / lastTable (m - 1) 1 := by
              rw [div_le_div_iff₀ hb1 hb2]; exact_mod_cast ih (by omega) (by omega)
            have hi23 : (lastTable m 2 : ℚ) / lastTable (m - 1) 1 ≤
                (lastTable m 1 : ℚ) / lastTable (m - 1) 0 := by
              rw [div_le_div_iff₀ hb2 hb3]; exact_mod_cast lem_ank_rec_2_k_one (by omega : 4 ≤ m)
            have hm23 := mediant_between (a := (lastTable m 2 : ℚ)) (b := (lastTable m 1 : ℚ))
              hb2 hb3
            rw [min_eq_left hi23] at hm23
            have htop_med := (mediant_between (a := (lastTable m 3 : ℚ))
              (b := (lastTable m 2 : ℚ) + lastTable m 1) hb1 (add_pos hb2 hb3)).2
            rw [max_eq_right (le_trans hi12 hm23.1)] at htop_med
            have hq : ((lastTable (m + 1) 3 : ℚ)) / (lastTable m 2 : ℚ) ≤
                (lastTable (m + 1) 2 : ℚ) / (lastTable m 1 : ℚ) := by
              have hL : (lastTable (m + 1) 3 : ℚ) / lastTable m 2 =
                  ((lastTable m 3 : ℚ) + lastTable m 2 + lastTable m 1) /
                    ((lastTable (m - 1) 2 : ℚ) + lastTable (m - 1) 1 +
                      lastTable (m - 1) 0) := by
                congr 1
                · rw [hr1]; push_cast; norm_num
                · rw [hr2]; push_cast; norm_num
              have hR : (lastTable (m + 1) 2 : ℚ) / lastTable m 1 =
                  ((lastTable m 2 : ℚ) + lastTable m 1 + lastTable m 0) /
                    ((lastTable (m - 1) 1 : ℚ) + lastTable (m - 1) 0) := by
                congr 1
                · rw [hr3]; push_cast; norm_num
                · exact_mod_cast hr4
              rw [hL, hR]
              have h0 : (0 : ℚ) ≤ lastTable m 0 := by
                exact_mod_cast le_of_lt (lastTable_pos (by omega) le_rfl (by omega))
              have hden : 0 ≤ (lastTable (m - 1) 1 : ℚ) + lastTable (m - 1) 0 := by positivity
              have hstep := div_le_div_of_nonneg_right
                (by linarith : (lastTable m 2 : ℚ) + lastTable m 1 ≤
                  lastTable m 2 + lastTable m 1 + lastTable m 0) hden
              simp only [← add_assoc] at htop_med
              exact le_trans htop_med hstep
            have hd1 : (0 : ℚ) < lastTable m 2 := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have hd2 : (0 : ℚ) < lastTable m 1 := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            rw [show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring]
            exact_mod_cast (div_le_div_iff₀ hd1 hd2).mp hq
          · have hr1 : lastTable (m + 1) (k + 1) =
                lastTable m (k + 1) + lastTable m k + lastTable m (k - 1) := by
              simpa [show k + 1 - 1 = k by ring, show k + 1 - 2 = k - 1 by ring] using
                lastTable_recurrence_lt (ℓ := m + 1) (k := k + 1) (by omega) (by omega) (by omega)
            have hr2 := lastTable_recurrence_lt (ℓ := m) (k := k) (by omega) (by omega) (by omega)
            have hr3 := lastTable_recurrence_lt (ℓ := m + 1) (k := k)
              (by omega) (by omega) (by omega)
            have hr4 : lastTable m (k - 1) =
                lastTable (m - 1) (k - 1) + lastTable (m - 1) (k - 2) +
                  lastTable (m - 1) (k - 3) := by
              simpa [show k - 1 - 1 = k - 2 by ring, show k - 1 - 2 = k - 3 by ring] using
                lastTable_recurrence_lt (ℓ := m) (k := k - 1) (by omega) (by omega) (by omega)
            have hb1 : (0 : ℚ) < lastTable (m - 1) k := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have hb2 : (0 : ℚ) < lastTable (m - 1) (k - 1) := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have hb3 : (0 : ℚ) < lastTable (m - 1) (k - 2) := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have hb4 : (0 : ℚ) < lastTable (m - 1) (k - 3) := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have h12 : (lastTable m (k + 1) : ℚ) / lastTable (m - 1) k ≤
                (lastTable m k : ℚ) / lastTable (m - 1) (k - 1) := by
              rw [div_le_div_iff₀ hb1 hb2]; exact_mod_cast ih (by omega) (by omega)
            have h23 : (lastTable m k : ℚ) / lastTable (m - 1) (k - 1) ≤
                (lastTable m (k - 1) : ℚ) / lastTable (m - 1) (k - 2) := by
              have h_ih := ih (k := k - 1) (by omega) (by omega)
              rw [show k - 1 + 1 = k by ring, show k - 1 - 1 = k - 2 by ring] at h_ih
              rw [div_le_div_iff₀ hb2 hb3]
              exact_mod_cast h_ih
            have h34 : (lastTable m (k - 1) : ℚ) / lastTable (m - 1) (k - 2) ≤
                (lastTable m (k - 2) : ℚ) / lastTable (m - 1) (k - 3) := by
              have h_ih := ih (k := k - 2) (by omega) (by omega)
              rw [show k - 2 + 1 = k - 1 by ring, show k - 2 - 1 = k - 3 by ring] at h_ih
              rw [div_le_div_iff₀ hb3 hb4]
              exact_mod_cast h_ih
            have hmed := lem_frac_3_rat hb1 hb2 hb3 hb4 h12 h23 h34
            have hq : (lastTable (m + 1) (k + 1) : ℚ) / lastTable m k ≤
                (lastTable (m + 1) k : ℚ) / lastTable m (k - 1) := by
              have hL : (lastTable (m + 1) (k + 1) : ℚ) / lastTable m k =
                  ((lastTable m (k + 1) : ℚ) + lastTable m k + lastTable m (k - 1)) /
                    ((lastTable (m - 1) k : ℚ) + lastTable (m - 1) (k - 1) +
                      lastTable (m - 1) (k - 2)) := by
                congr 1 <;> [exact_mod_cast hr1; exact_mod_cast hr2]
              have hR : (lastTable (m + 1) k : ℚ) / lastTable m (k - 1) =
                  ((lastTable m k : ℚ) + lastTable m (k - 1) + lastTable m (k - 2)) /
                    ((lastTable (m - 1) (k - 1) : ℚ) + lastTable (m - 1) (k - 2) +
                      lastTable (m - 1) (k - 3)) := by
                congr 1 <;> [exact_mod_cast hr3; exact_mod_cast hr4]
              rw [hL, hR]
              exact hmed
            have hd1 : (0 : ℚ) < lastTable m k := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            have hd2 : (0 : ℚ) < lastTable m (k - 1) := by
              exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
            exact_mod_cast (div_le_div_iff₀ hd1 hd2).mp hq

/-- Repaired `lem:ank:rec:2` over `ℚ`: for $\ell \ge 7$ and $1 \le k \le \ell - 1$,
$\frac{\mathrm{last}_{\ell,k+1}}{\mathrm{last}_{\ell-1,k}} \le
\frac{\mathrm{last}_{\ell,k}}{\mathrm{last}_{\ell-1,k-1}}$. -/
theorem lem_ank_rec_2_repaired {ℓ : ℕ} {k : ℤ} (hℓ : 7 ≤ ℓ) (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ - 1) :
    (lastTable ℓ (k + 1) : ℚ) / (lastTable (ℓ - 1) k : ℚ) ≤
      (lastTable ℓ k : ℚ) / (lastTable (ℓ - 1) (k - 1) : ℚ) := by
  have hd1 : (0 : ℚ) < lastTable (ℓ - 1) k := by
    exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
  have hd2 : (0 : ℚ) < lastTable (ℓ - 1) (k - 1) := by
    exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
  rw [div_le_div_iff₀ hd1 hd2]
  exact_mod_cast lem_ank_rec_2_repaired_int hℓ hk1 hk2

/-- Special case $\ell = 5$ of `lem:ank:rec:2`: for $1 \le k \le 4$,
$\frac{\mathrm{last}_{5,k+1}}{\mathrm{last}_{4,k}} \le
\frac{\mathrm{last}_{5,k}}{\mathrm{last}_{4,k-1}}$. -/
theorem lem_ank_rec_2_five {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ 4) :
    (lastTable 5 (k + 1) : ℚ) / (lastTable 4 k : ℚ) ≤
      (lastTable 5 k : ℚ) / (lastTable 4 (k - 1) : ℚ) := by
  have hd1 : (0 : ℚ) < lastTable 4 k := by
    exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
  have hd2 : (0 : ℚ) < lastTable 4 (k - 1) := by
    exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
  rw [div_le_div_iff₀ hd1 hd2]
  exact_mod_cast lem_ank_rec_2_small (Or.inl rfl) hk1 hk2

/-- Repaired Part (1) of `cor:ank:rec`: for $\ell \ge 7$ and $1 \le k \le \ell - 1$,
$\frac{\mathrm{last}_{\ell,k+1}}{\mathrm{last}_{\ell,k}} \le
\frac{\mathrm{last}_{\ell-1,k}}{\mathrm{last}_{\ell-1,k-1}}$. -/
theorem cor_ank_rec_part1_repaired {ℓ : ℕ} {k : ℤ} (hℓ : 7 ≤ ℓ) (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ - 1) :
    (lastTable ℓ (k + 1) : ℚ) / (lastTable ℓ k : ℚ) ≤
      (lastTable (ℓ - 1) k : ℚ) / (lastTable (ℓ - 1) (k - 1) : ℚ) := by
  have hd1 : (0 : ℚ) < lastTable ℓ k := by
    exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
  have hd2 : (0 : ℚ) < lastTable (ℓ - 1) (k - 1) := by
    exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
  rw [div_le_div_iff₀ hd1 hd2]
  have hint := lem_ank_rec_2_repaired_int hℓ hk1 hk2
  exact_mod_cast (by linarith :
    lastTable ℓ (k + 1) * lastTable (ℓ - 1) (k - 1) ≤ lastTable (ℓ - 1) k * lastTable ℓ k)

/-- Special case $\ell = 5$ of Part (1) of `cor:ank:rec`: for $1 \le k \le 4$,
$\frac{\mathrm{last}_{5,k+1}}{\mathrm{last}_{5,k}} \le
\frac{\mathrm{last}_{4,k}}{\mathrm{last}_{4,k-1}}$. -/
theorem cor_ank_rec_part1_five {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ 4) :
    (lastTable 5 (k + 1) : ℚ) / (lastTable 5 k : ℚ) ≤
      (lastTable 4 k : ℚ) / (lastTable 4 (k - 1) : ℚ) := by
  have hd1 : (0 : ℚ) < lastTable 5 k := by
    exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
  have hd2 : (0 : ℚ) < lastTable 4 (k - 1) := by
    exact_mod_cast lastTable_pos (by omega) (by omega) (by omega)
  rw [div_le_div_iff₀ hd1 hd2]
  have hint := lem_ank_rec_2_small (Or.inl rfl) hk1 hk2
  exact_mod_cast (by linarith :
    lastTable 5 (k + 1) * lastTable 4 (k - 1) ≤ lastTable 4 k * lastTable 5 k)

/-- Repaired Part (2) of `cor:ank:rec`: for $1 \le r \le k$ and $r + 6 \le \ell$ with
$k \le \ell - 1$,
$\frac{\mathrm{last}_{\ell,k+1}}{\mathrm{last}_{\ell,k}} \le
\frac{\mathrm{last}_{\ell-r,k+1-r}}{\mathrm{last}_{\ell-r,k-r}}$. -/
theorem cor_ank_rec_part2_repaired {ℓ r : ℕ} {k : ℤ} (hr1 : 1 ≤ r) (hrk : (r : ℤ) ≤ k)
    (hrℓ : r + 6 ≤ ℓ) (hk : k ≤ ℓ - 1) :
    (lastTable ℓ (k + 1) : ℚ) / (lastTable ℓ k : ℚ) ≤
      (lastTable (ℓ - r) (k + 1 - r) : ℚ) / (lastTable (ℓ - r) (k - r) : ℚ) := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  clear hr1
  induction d generalizing ℓ k with
  | zero =>
    simpa [show k + 1 - ((0 + 1 : ℕ) : ℤ) = k by ring] using
      cor_ank_rec_part1_repaired (by omega) (by omega) hk
  | succ d ih =>
    have h1 := ih hk (by omega) (by omega)
    have h2 := cor_ank_rec_part1_repaired (ℓ := ℓ - (d + 1)) (k := k - (d + 1))
      (by omega) (by omega) (by omega)
    push_cast at h1 h2 ⊢
    rw [show ℓ - (d + 1) - 1 = ℓ - (d + 1 + 1) by omega,
      show k - ((d : ℤ) + 1) + 1 = k + 1 - ((d : ℤ) + 1) by ring,
      show k - ((d : ℤ) + 1) - 1 = k - ((d : ℤ) + 1 + 1) by ring] at h2
    rw [show k + 1 - ((d : ℤ) + 1 + 1) = k - ((d : ℤ) + 1) by ring]
    exact le_trans h1 h2

/-! ### Full unconditional proof of `lem:ank:rec` ($\ell \ge 3$, $0 \le k \le \ell - 1$) -/

private lemma pCoeff_req_excess_boundary {m : ℕ} (hm : 3 ≤ m) :
    4 * ((m : ℤ) + 2) * pCoeff m ((m : ℤ) - 2) ≤
      (4 * (m : ℤ) - 1) * pCoeff m ((m : ℤ) - 1) := by
  have hderiv := pCoeff_deriv_top m (by omega)
  have hhi := (broad_ratio_int m hm).2
  linarith

private lemma pCoeff_req_excess {ℓ : ℕ} {k : ℤ} (hℓ : 3 ≤ ℓ) (hk1 : 1 ≤ k) (hk : k ≤ ℓ - 1) :
    4 * (2 * (ℓ : ℤ) - k + 1) * pCoeff ℓ (k - 1) ≤ (2 * (ℓ : ℤ) + 2 * k + 1) * pCoeff ℓ k := by
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 3 := ⟨ℓ - 3, by omega⟩
  clear hℓ
  induction d generalizing k with
  | zero =>
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · have hp1 : pCoeff 3 1 = 3 := by rw [pCoeff_def, trinomCoeff_one_right]; norm_num
      have hp0 : pCoeff 3 0 = 1 := by rw [pCoeff_def, trinomCoeff_zero_right]
      norm_num [hp1, hp0]
    · simpa using pCoeff_req_excess_boundary (m := 3) le_rfl
  | succ d ih =>
    set m : ℕ := d + 3
    rw [show d + 1 + 3 = m + 1 by omega] at hk ⊢
    by_cases hk_top : k = m
    · subst hk_top
      have hb := pCoeff_req_excess_boundary (m := m + 1) (by omega)
      push_cast at hb ⊢
      rw [show (m : ℤ) + 1 + 2 = m + 3 by ring,
        show (m : ℤ) + 1 - 2 = m - 1 by ring, show (m : ℤ) + 1 - 1 = m by ring] at hb
      rw [show 2 * ((m : ℤ) + 1) - m + 1 = m + 3 by ring,
        show 2 * ((m : ℤ) + 1) + 2 * m + 1 = 4 * ((m : ℤ) + 1) - 1 by ring]
      exact hb
    · have hih := ih hk1 (by omega)
      set kn : ℕ := k.toNat
      have hkn_eq : (kn : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hkn1 : 1 ≤ kn := by omega
      have hstepK : (2 * (m : ℤ) - k + 2) * pCoeff (m + 1) k =
          ((m : ℤ) + 1) * (2 * pCoeff m k + pCoeff m (k - 1)) := by
        have h := trinom_step_identity 1 m kn
        rw [hkn_eq, Nat.cast_one, one_mul] at h
        simpa [pCoeff_def] using h
      have hstepKm1 : (2 * (m : ℤ) - k + 3) * pCoeff (m + 1) (k - 1) =
          ((m : ℤ) + 1) * (2 * pCoeff m (k - 1) + pCoeff m (k - 2)) := by
        have h := trinom_step_identity 1 m (kn - 1)
        rw [show ((kn - 1 : ℕ) : ℤ) = k - 1 by omega,
          show 2 * (m : ℤ) - (k - 1) + 2 = 2 * m - k + 3 by ring,
          show k - 1 - 1 = k - 2 by ring, Nat.cast_one, one_mul] at h
        simpa [pCoeff_def] using h
      have hderiv : k * pCoeff m k =
          ((m : ℤ) - k + 1) * pCoeff m (k - 1) + (2 * (m : ℤ) - k + 2) * pCoeff m (k - 2) := by
        have h := trinom_deriv_rec 1 m (kn - 1)
        rw [show ((kn - 1 : ℕ) : ℤ) = k - 1 by omega,
          show k - 1 + 1 = k by ring, show (m : ℤ) - (k - 1) = m - k + 1 by ring,
          show 2 * (m : ℤ) - (k - 1) + 1 = 2 * m - k + 2 by ring,
          show k - 1 - 1 = k - 2 by ring, Nat.cast_one, one_mul] at h
        simpa [pCoeff_def] using h
      set P0 := pCoeff m (k - 1)
      set P1 := pCoeff m k
      set Pm2 := pCoeff m (k - 2)
      set E := (2 * (m : ℤ) + 2 * k + 1) * P1 - 4 * (2 * (m : ℤ) - k + 1) * P0
      have hE : 0 ≤ E := by dsimp [E]; linarith
      have hP0 : 0 ≤ P0 := trinomCoeff_nonneg 1 m (k - 1)
      have hPm2 : (2 * (m : ℤ) - k + 2) * Pm2 = k * P1 - (m - k + 1) * P0 := by linarith
      have hid1 : (2 * (m : ℤ) - k + 2) *
            ((2 * ((m + 1 : ℕ) : ℤ) + 2 * k + 1) * pCoeff (m + 1) k -
              4 * (2 * ((m + 1 : ℕ) : ℤ) - k + 1) * pCoeff (m + 1) (k - 1)) =
          ((m : ℤ) + 1) * ((4 * m + 6) * P1 - (10 * m - 6 * k + 9) * P0) := by
        push_cast
        calc
          (2 * (m : ℤ) - k + 2) *
              ((2 * (m + 1) + 2 * k + 1) * pCoeff (m + 1) k -
                4 * (2 * (m + 1) - k + 1) * pCoeff (m + 1) (k - 1))
              = (2 * (m + 1) + 2 * k + 1) * ((2 * m - k + 2) * pCoeff (m + 1) k) -
                  4 * (2 * m - k + 2) * ((2 * m - k + 3) * pCoeff (m + 1) (k - 1)) := by ring
          _ = (2 * (m + 1) + 2 * k + 1) * ((m + 1) * (2 * P1 + P0)) -
                  4 * (m + 1) * (2 * (2 * m - k + 2) * P0 + (2 * m - k + 2) * Pm2) := by
                rw [hstepK, hstepKm1]; ring
          _ = (2 * (m + 1) + 2 * k + 1) * ((m + 1) * (2 * P1 + P0)) -
                  4 * (m + 1) * (2 * (2 * m - k + 2) * P0 + (k * P1 - (m - k + 1) * P0)) := by
                rw [hPm2]
          _ = _ := by ring
      have hid2 : (2 * (m : ℤ) + 2 * k + 1) * ((4 * m + 6) * P1 - (10 * m - 6 * k + 9) * P0) =
          2 * (2 * (m : ℤ) + 3) * E + 3 * (2 * m - 2 * k + 5) * (2 * m - 2 * k + 1) * P0 := by
        dsimp [E]; ring
      have ht1 : 0 ≤ 2 * (2 * (m : ℤ) + 3) * E := mul_nonneg (by positivity) hE
      have ht2 : 0 ≤ 3 * (2 * (m : ℤ) - 2 * k + 5) * (2 * m - 2 * k + 1) * P0 :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) hP0
      have hpos1 : 0 < 2 * (m : ℤ) + 2 * k + 1 := by omega
      have hpos2 : 0 < 2 * (m : ℤ) - k + 2 := by omega
      have hlin_nn : 0 ≤ (4 * (m : ℤ) + 6) * P1 - (10 * m - 6 * k + 9) * P0 := by nlinarith
      have hmul_nn : 0 ≤ ((m : ℤ) + 1) * ((4 * m + 6) * P1 - (10 * m - 6 * k + 9) * P0) :=
        mul_nonneg (by positivity) hlin_nn
      nlinarith

/-- Cross-multiplied integer form of `lem:ank:rec` for all $\ell \ge 3$ and $0 \le k \le \ell - 1$:
$\mathrm{trinomDiff}\ 1\ \ell\ (k+1) \cdot \mathrm{trinomDiff}\ 2\ \ell\ k \le
\mathrm{trinomDiff}\ 1\ \ell\ k \cdot \mathrm{trinomDiff}\ 2\ \ell\ (k+1)$. -/
theorem lem_ank_rec_int {ℓ : ℕ} {k : ℤ} (hℓ : 3 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k ≤ ℓ - 1) :
    trinomDiff 1 ℓ (k + 1) * trinomDiff 2 ℓ k ≤
      trinomDiff 1 ℓ k * trinomDiff 2 ℓ (k + 1) := by
  by_cases hk_zero : k = 0
  · subst hk_zero
    have h1_0 : trinomDiff 1 ℓ 0 = 1 := by
      rw [trinomDiff_def, trinomCoeff_zero_right, trinomCoeff_of_neg (by omega), sub_zero]
    have h1_1 : trinomDiff 1 ℓ 1 = (ℓ : ℤ) - 1 := by
      rw [trinomDiff_def, trinomCoeff_one_right, show (1 : ℤ) - 1 = 0 by ring,
        trinomCoeff_zero_right, Nat.cast_one, one_mul]
    have h2_0 : trinomDiff 2 ℓ 0 = 1 := by rw [trinomDiff_two_eq_choose le_rfl]; norm_num
    have h2_1 : trinomDiff 2 ℓ 1 = 2 * (ℓ : ℤ) - 1 := by
      rw [trinomDiff_two_eq_choose (by omega)]; simp
    rw [zero_add, h1_0, h1_1, h2_0, h2_1]; omega
  · have hk1 : 1 ≤ k := by omega
    set kn : ℕ := k.toNat
    have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk0
    have hkn1 : 1 ≤ kn := by omega
    have hdiff2_succ : ((kn : ℤ) + 1) * trinomDiff 2 ℓ (k + 1) =
        (2 * (ℓ : ℤ) - 2 * kn - 1) * ((2 * ℓ).choose kn : ℤ) := by
      rw [trinomDiff_two_eq_choose (by omega), ite_eq_left (by omega : 1 ≤ k + 1),
        show (k + 1).toNat = kn + 1 by omega, show (k + 1 - 1).toNat = kn by omega]
      have hle : kn ≤ 2 * ℓ := by omega
      have hchz : ((2 * ℓ).choose (kn + 1) : ℤ) * ((kn : ℤ) + 1) =
          ((2 * ℓ).choose kn : ℤ) * (2 * (ℓ : ℤ) - kn) := by
        have := congr_arg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq (2 * ℓ) kn)
        push_cast [hle] at this; linarith
      calc
        ((kn : ℤ) + 1) * (((2 * ℓ).choose (kn + 1) : ℤ) - ((2 * ℓ).choose kn : ℤ))
            = ((2 * ℓ).choose (kn + 1) : ℤ) * ((kn : ℤ) + 1) -
                ((kn : ℤ) + 1) * ((2 * ℓ).choose kn : ℤ) := by ring
        _ = ((2 * ℓ).choose kn : ℤ) * (2 * (ℓ : ℤ) - kn) -
                ((kn : ℤ) + 1) * ((2 * ℓ).choose kn : ℤ) := by rw [hchz]
        _ = _ := by ring
    have hdiff2_cur : (2 * (ℓ : ℤ) - kn + 1) * trinomDiff 2 ℓ k =
        (2 * (ℓ : ℤ) - 2 * kn + 1) * ((2 * ℓ).choose kn : ℤ) := by
      rw [trinomDiff_two_eq_choose hk0, ite_eq_left hk1,
        show k.toNat = kn by omega, show (k - 1).toNat = kn - 1 by omega]
      have hch := Nat.choose_succ_right_eq (2 * ℓ) (kn - 1)
      rw [Nat.sub_add_cancel hkn1] at hch
      have hle : kn - 1 ≤ 2 * ℓ := by omega
      have hchz : ((2 * ℓ).choose kn : ℤ) * (kn : ℤ) =
          ((2 * ℓ).choose (kn - 1) : ℤ) * (2 * (ℓ : ℤ) - kn + 1) := by
        have := congr_arg (Nat.cast (R := ℤ)) hch
        push_cast [hkn1, hle] at this; linarith
      calc
        (2 * (ℓ : ℤ) - kn + 1) * (((2 * ℓ).choose kn : ℤ) - ((2 * ℓ).choose (kn - 1) : ℤ))
            = (2 * (ℓ : ℤ) - kn + 1) * ((2 * ℓ).choose kn : ℤ) -
                ((2 * ℓ).choose (kn - 1) : ℤ) * (2 * (ℓ : ℤ) - kn + 1) := by ring
        _ = _ := by rw [← hchz]; ring
    have hdiff1_succ : ((kn : ℤ) + 1) * trinomDiff 1 ℓ (k + 1) =
        ((ℓ : ℤ) - 2 * kn - 1) * pCoeff ℓ k + (2 * (ℓ : ℤ) - kn + 1) * pCoeff ℓ (k - 1) := by
      have hd := trinom_deriv_rec 1 ℓ kn
      rw [Nat.cast_one, one_mul] at hd
      rw [trinomDiff_def, show k + 1 - 1 = k by ring, mul_sub, ← hkn, hd, hkn,
        pCoeff_def, pCoeff_def]
      ring
    have hdiff1_cur : trinomDiff 1 ℓ k = pCoeff ℓ k - pCoeff ℓ (k - 1) := by
      rw [trinomDiff_def, pCoeff_def, pCoeff_def]
    set B : ℤ := ((2 * ℓ).choose kn : ℤ)
    have hB : 0 < B := Int.natCast_pos.mpr (Nat.choose_pos (by omega : kn ≤ 2 * ℓ))
    have hid : ((kn : ℤ) + 1) * (2 * (ℓ : ℤ) - kn + 1) *
          (trinomDiff 1 ℓ k * trinomDiff 2 ℓ (k + 1) -
            trinomDiff 1 ℓ (k + 1) * trinomDiff 2 ℓ k) =
        B * ((ℓ : ℤ) - kn) *
          ((2 * (ℓ : ℤ) + 2 * kn + 1) * pCoeff ℓ k -
            4 * (2 * (ℓ : ℤ) - kn + 1) * pCoeff ℓ (k - 1)) := by
      calc
        ((kn : ℤ) + 1) * (2 * (ℓ : ℤ) - kn + 1) *
            (trinomDiff 1 ℓ k * trinomDiff 2 ℓ (k + 1) -
              trinomDiff 1 ℓ (k + 1) * trinomDiff 2 ℓ k)
            = (2 * (ℓ : ℤ) - kn + 1) * trinomDiff 1 ℓ k *
                (((kn : ℤ) + 1) * trinomDiff 2 ℓ (k + 1)) -
                (((kn : ℤ) + 1) * trinomDiff 1 ℓ (k + 1)) *
                  ((2 * (ℓ : ℤ) - kn + 1) * trinomDiff 2 ℓ k) := by ring
        _ = (2 * (ℓ : ℤ) - kn + 1) * (pCoeff ℓ k - pCoeff ℓ (k - 1)) *
                ((2 * (ℓ : ℤ) - 2 * kn - 1) * B) -
                (((ℓ : ℤ) - 2 * kn - 1) * pCoeff ℓ k +
                  (2 * (ℓ : ℤ) - kn + 1) * pCoeff ℓ (k - 1)) *
                  ((2 * (ℓ : ℤ) - 2 * kn + 1) * B) := by
              rw [hdiff2_succ, hdiff2_cur, hdiff1_succ, hdiff1_cur]
        _ = _ := by ring
    have hex := pCoeff_req_excess hℓ hk1 hk
    have hex' : 4 * (2 * (ℓ : ℤ) - kn + 1) * pCoeff ℓ (k - 1) ≤
        (2 * (ℓ : ℤ) + 2 * kn + 1) * pCoeff ℓ k := by
      rwa [hkn]
    have hsc_pos : 0 < ((kn : ℤ) + 1) * (2 * (ℓ : ℤ) - kn + 1) :=
      mul_pos (by positivity) (by omega)
    have hrhs_nn : 0 ≤ B * ((ℓ : ℤ) - kn) *
        ((2 * (ℓ : ℤ) + 2 * kn + 1) * pCoeff ℓ k -
          4 * (2 * (ℓ : ℤ) - kn + 1) * pCoeff ℓ (k - 1)) :=
      mul_nonneg (mul_nonneg (le_of_lt hB) (by omega)) (by linarith)
    by_contra hlt
    have hneg : ((kn : ℤ) + 1) * (2 * (ℓ : ℤ) - kn + 1) *
        (trinomDiff 1 ℓ k * trinomDiff 2 ℓ (k + 1) -
          trinomDiff 1 ℓ (k + 1) * trinomDiff 2 ℓ k) < 0 :=
      mul_neg_of_pos_of_neg hsc_pos (by linarith)
    linarith

/-- Uniform rational form of `lem:ank:rec` for all $\ell \ge 3$ and $0 \le k \le \ell - 1$. -/
theorem lem_ank_rec_div {ℓ : ℕ} {k : ℤ} (hℓ : 3 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k ≤ ℓ - 1) :
    (lastTable ℓ (k + 1) : ℚ) / (trinomDiff 2 ℓ (k + 1) : ℚ) ≤
      (lastTable ℓ k : ℚ) / (trinomDiff 2 ℓ k : ℚ) := by
  have hd1 : (0 : ℚ) < trinomDiff 2 ℓ (k + 1) := by
    exact_mod_cast trinomDiff_two_pos (by omega) (by omega) (by omega)
  have hd2 : (0 : ℚ) < trinomDiff 2 ℓ k := by
    exact_mod_cast trinomDiff_two_pos (by omega) hk0 (by omega)
  rw [div_le_div_iff₀ hd1 hd2, lastTable_of_mem (by omega) (by omega),
    lastTable_of_mem hk0 (by omega), lastEntry_def, lastEntry_def]
  exact_mod_cast lem_ank_rec_int hℓ hk0 hk

/-- Lemma `lem:ank:rec` (`TwoRow.tex:171-178`): for $\ell \ge 3$ and $1 \le k \le \ell - 1$,
$\frac{\mathrm{last}_{\ell,k+1}}{\binom{2\ell}{k+1} - \binom{2\ell}{k}} \le
\frac{\mathrm{last}_{\ell,k}}{\binom{2\ell}{k} - \binom{2\ell}{k-1}}$. -/
theorem lem_ank_rec {ℓ k : ℕ} (hℓ : 3 ≤ ℓ) (hk1 : 1 ≤ k) (hk : k ≤ ℓ - 1) :
    (lastTable ℓ ((k : ℤ) + 1) : ℚ) /
        (((2 * ℓ).choose (k + 1) : ℚ) - ((2 * ℓ).choose k : ℚ)) ≤
      (lastTable ℓ k : ℚ) /
        (((2 * ℓ).choose k : ℚ) - ((2 * ℓ).choose (k - 1) : ℚ)) := by
  have h1 : (trinomDiff 2 ℓ ((k : ℤ) + 1) : ℚ) =
      ((2 * ℓ).choose (k + 1) : ℚ) - ((2 * ℓ).choose k : ℚ) := by
    rw [trinomDiff_two_eq_choose (by omega), ite_eq_left (by omega : 1 ≤ (k : ℤ) + 1),
      show ((k : ℤ) + 1).toNat = k + 1 by omega, show ((k : ℤ) + 1 - 1).toNat = k by omega]
    push_cast; rfl
  have h2 : (trinomDiff 2 ℓ k : ℚ) =
      ((2 * ℓ).choose k : ℚ) - ((2 * ℓ).choose (k - 1) : ℚ) := by
    rw [trinomDiff_two_eq_choose (by omega), ite_eq_left (by omega : (1 : ℤ) ≤ k),
      show (k : ℤ).toNat = k by omega, show ((k : ℤ) - 1).toNat = k - 1 by omega]
    push_cast; rfl
  rw [← h1, ← h2]
  exact lem_ank_rec_div hℓ (by positivity) (by omega)

end Papers.arxiv_2307_15985

end
