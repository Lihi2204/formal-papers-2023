module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11229.EvenNihoKernel

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-Degree Niho-Type Trace Monomial $\mathrm{tr}_n(x^{2^r + 3})$ ($n = 2r$)

This module formalizes Section 3.2 (`main.tex:879-1047`) and `Theorem \ref{theorem_2}`
(`main.tex:383-393`) of `arXiv:2309.11229v1`, deriving the first-order nonlinearity distributions
`\eqref{odd_r}` and `\eqref{even_r}` and the second-order nonlinearity lower bound for
$f(x) = \mathrm{tr}_n(x^{2^r + 3})$ over $\mathbb{F}_{2^n}$ with $n = 2r$ ($r \ge 1$).

## Main results

- `firstNonlinearity_deriv_evenNihoFunc_odd`, `firstNonlinearity_deriv_evenNihoFunc_even`:
  equations `\eqref{odd_r}` and `\eqref{even_r}` (`main.tex:1019-1039`).
- `nonlinearityOrder_two_evenNihoFunc_odd`, `nonlinearityOrder_two_evenNihoFunc_even`,
  `nonlinearityOrder_two_evenNihoFunc`: `Theorem \ref{theorem_2}` (`main.tex:383-393`).
- `nonlinearityOrder_two_evenNihoFunc_ge_sub_two_pow`: explicit asymptotic-form lower bound
  $\mathrm{nl}_2(f) \ge 2^{n-1} - 2^{\frac{3n}{4}-\frac{1}{2}} - \frac{1}{2}\cdot 2^{\frac{n}{2}}$.

## Source correspondence

- `main.tex:383-393` (`Theorem \ref{theorem_2}`) and `main.tex:1015-1047` (Section 3.2).
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

/-! ### 1. First-Order Nonlinearity of $D_a f$ (`\eqref{odd_r}` and `\eqref{even_r}`) -/

section DerivativeNonlinearities

/-- Equation `\eqref{odd_r}` (`main.tex:1019-1025`): first-order nonlinearity of $D_a f$ when `r`
is odd (`n = Module.finrank (ZMod 2) F = 2 * r`). -/
theorem firstNonlinearity_deriv_evenNihoFunc_odd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (hodd : Odd r)
    (a : F) :
    let n := Module.finrank (ZMod 2) F
    (a ∈ IntermediateField.frobeniusPow (ZMod 2) F r ∧ a ≠ 0 →
      firstNonlinearity F (deriv a (evenNihoFunc F r)) =
        2 ^ (n - 1) - 2 ^ ((n + r - 1) / 2)) ∧
    (a ∉ IntermediateField.frobeniusPow (ZMod 2) F r →
      firstNonlinearity F (deriv a (evenNihoFunc F r)) =
        2 ^ (n - 1) - 2 ^ (n / 2)) := by
  intro n
  have hnl := firstNonlinearity_quadratic (isQuadraticFunction_deriv_evenNihoFunc F r a)
  change firstNonlinearity F (deriv a (evenNihoFunc F r)) =
    2 ^ (n - 1) - 2 ^ ((n + Module.finrank (ZMod 2)
      (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a))) / 2 - 1) at hnl
  refine ⟨fun ⟨ha, ha0⟩ ↦ ?_, fun ha ↦ ?_⟩
  · rw [hnl, finrank_linearKernel_deriv_evenNihoFunc_of_odd hr hodd ha ha0]
    congr 2
    omega
  · rw [hnl, finrank_linearKernel_deriv_evenNihoFunc_of_notMem hr ha]
    congr 2
    omega

/-- Equation `\eqref{even_r}` (`main.tex:1032-1039`): first-order nonlinearity of $D_a f$ when `r`
is even (`n = Module.finrank (ZMod 2) F = 2 * r`). -/
theorem firstNonlinearity_deriv_evenNihoFunc_even {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (heven : Even r)
    (a : F) :
    let n := Module.finrank (ZMod 2) F
    (a ∈ evenNihoCubes F r →
      firstNonlinearity F (deriv a (evenNihoFunc F r)) =
        2 ^ (n - 1) - 2 ^ ((n + r) / 2)) ∧
    (a ∈ IntermediateField.frobeniusPow (ZMod 2) F r ∧ a ≠ 0 ∧ a ∉ evenNihoCubes F r →
      firstNonlinearity F (deriv a (evenNihoFunc F r)) =
        2 ^ (n - 1) - 2 ^ ((n + r) / 2 - 1)) ∧
    (a ∉ IntermediateField.frobeniusPow (ZMod 2) F r →
      firstNonlinearity F (deriv a (evenNihoFunc F r)) =
        2 ^ (n - 1) - 2 ^ (n / 2)) := by
  intro n
  have hnl := firstNonlinearity_quadratic (isQuadraticFunction_deriv_evenNihoFunc F r a)
  change firstNonlinearity F (deriv a (evenNihoFunc F r)) =
    2 ^ (n - 1) - 2 ^ ((n + Module.finrank (ZMod 2)
      (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a))) / 2 - 1) at hnl
  refine ⟨fun ha ↦ ?_, fun ⟨ha, ha0, hna⟩ ↦ ?_, fun ha ↦ ?_⟩
  · rw [hnl, finrank_linearKernel_deriv_evenNihoFunc_of_even_mem_cubes hr heven ha]
    congr 2
    omega
  · rw [hnl, finrank_linearKernel_deriv_evenNihoFunc_of_even_notMem_cubes hr hna ha ha0]
  · rw [hnl, finrank_linearKernel_deriv_evenNihoFunc_of_notMem hr ha]
    congr 2
    omega

end DerivativeNonlinearities

/-! ### 2. Second-Order Nonlinearity Lower Bound (`Theorem \ref{theorem_2}`) -/

section SecondOrderLowerBound

private lemma firstNonlinearity_deriv_zero {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (f : F → ZMod 2) : firstNonlinearity F (deriv 0 f) = 0 := by
  rw [deriv_zero]
  have hle : nonlinearityOrder F 1 (0 : F → ZMod 2) ≤ hammingDist (0 : F → ZMod 2) 0 :=
    nonlinearityOrder_le_hammingDist ((rmCodeOver F 1).zero_mem)
  rw [hammingDist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

private lemma rpow_two_natCast (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]

private lemma card_filter_frobeniusPow {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r)
    [DecidablePred (· ∈ IntermediateField.frobeniusPow (ZMod 2) F r)] :
    #(Finset.univ.filter fun a : F ↦ a ∈ IntermediateField.frobeniusPow (ZMod 2) F r) = 2 ^ r := by
  have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) (d := r)
    ⟨2, hr.trans (mul_comm 2 r)⟩
  rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  exact hc

private lemma three_dvd_two_pow_sub_one_of_even {r : ℕ} (heven : Even r) :
    3 ∣ 2 ^ r - 1 := by
  rcases heven with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hge : 1 ≤ 2 ^ (m + m) := Nat.one_le_pow _ _ two_pos
    have hpow : 2 ^ (m + 1 + (m + 1)) - 1 = 4 * (2 ^ (m + m) - 1) + 3 := by
      rw [show m + 1 + (m + 1) = (m + m) + 2 by ring, pow_add]
      omega
    rw [hpow]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) dvd_rfl

/-- `Theorem \ref{theorem_2}` (odd `r` case, `main.tex:388, 1018-1030`):
for $f(x) = \mathrm{tr}_n(x^{2^r + 3})$ with $n = 2r$ and $r$ odd ($r \ge 1$). -/
theorem nonlinearityOrder_two_evenNihoFunc_odd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (hodd : Odd r) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (evenNihoFunc F r) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((3 : ℝ) * n / 2 + 1) +
          (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) - (2 : ℝ) ^ n -
          (2 : ℝ) ^ ((3 : ℝ) * n / 4 + 1 / 2)) := by
  classical
  intro n
  have hr1 : 1 ≤ r := by
    have hpos : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
    omega
  have hn2 : 2 ≤ n := by change 2 ≤ Module.finrank (ZMod 2) F; omega
  have hlower := lower_nonlinearity_of_deriv (by omega : (1 : ℤ) ≤ 2) (evenNihoFunc F r)
  change (nonlinearityOrder F 2 (evenNihoFunc F r) : ℝ) ≥
    (2 : ℝ) ^ (n - 1) - (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (2 * n) -
      2 * ∑ a : F, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ)) at hlower
  refine hlower.trans_eq' ?_
  refine congrArg (fun t : ℝ ↦ (2 : ℝ) ^ (n - 1) - (1 / 2 : ℝ) * Real.sqrt t) ?_
  set SFr : Finset F :=
    Finset.univ.filter fun a : F ↦ a ∈ IntermediateField.frobeniusPow (ZMod 2) F r
  set S1 : Finset F := SFr.erase 0
  set S2 : Finset F := Finset.univ \ SFr
  have h0Fr : (0 : F) ∈ SFr := by simp [SFr]
  have hSFr_card : #SFr = 2 ^ r := card_filter_frobeniusPow hr
  have hS1_card : #S1 = 2 ^ r - 1 := by
    rw [Finset.card_erase_of_mem h0Fr, hSFr_card]
  have hS2_card : #S2 = 2 ^ n - 2 ^ r := by
    have hsub : SFr ⊆ Finset.univ := Finset.subset_univ SFr
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, BooleanFunction.card_eq_two_pow_finrank,
      hSFr_card]
  have hsplit_sum : ∑ a : F, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) =
      ∑ a ∈ S1, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) +
        ∑ a ∈ S2, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) := by
    have hpart1 : ∑ a : F, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) =
        ∑ a ∈ SFr, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) +
          ∑ a ∈ S2, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) := by
      rw [add_comm]
      exact (Finset.sum_sdiff (Finset.subset_univ SFr)).symm
    have hpart0 : ∑ a ∈ SFr, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) =
        (firstNonlinearity F (deriv 0 (evenNihoFunc F r)) : ℝ) +
          ∑ a ∈ S1, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) :=
      (Finset.add_sum_erase SFr _ h0Fr).symm
    rw [hpart1, hpart0, firstNonlinearity_deriv_zero, Nat.cast_zero, zero_add]
  have hS1_sum : ∑ a ∈ S1, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) =
      ((2 : ℝ) ^ r - 1) * ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (((3 : ℝ) * r - 1) / 2)) := by
    have hpt : ∀ a ∈ S1, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) =
        (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (((3 : ℝ) * r - 1) / 2) := fun a ha ↦ by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S1, SFr] at ha
      rw [(firstNonlinearity_deriv_evenNihoFunc_odd hr hodd a).1 ⟨ha.2, ha.1⟩]
      have hle : (n + r - 1) / 2 ≤ n - 1 := by
        change (Module.finrank (ZMod 2) F + r - 1) / 2 ≤ _; omega
      rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos hle)]
      have hdiv2 : 2 * ((n + r - 1) / 2) = n + r - 1 := by
        rcases hodd with ⟨m, hm⟩
        change 2 * ((Module.finrank (ZMod 2) F + r - 1) / 2) = Module.finrank (ZMod 2) F + r - 1
        omega
      have hcast : ((n + r - 1 : ℕ) : ℝ) = (3 : ℝ) * r - 1 := by
        have : n = 2 * r := hr
        have h1 : 1 ≤ n + r := by omega
        rw [Nat.cast_sub h1, Nat.cast_add, this]
        push_cast
        ring
      have hdiv_r : (((n + r - 1) / 2 : ℕ) : ℝ) = ((n + r - 1 : ℕ) : ℝ) / 2 := by
        have h2' : (2 : ℝ) * (((n + r - 1) / 2 : ℕ) : ℝ) = ((n + r - 1 : ℕ) : ℝ) := by
          exact_mod_cast hdiv2
        linarith
      congr 1
      · push_cast; rfl
      · rw [rpow_two_natCast, hdiv_r, hcast]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hS1_card,
      Nat.cast_sub (Nat.one_le_pow _ _ two_pos)]
    push_cast
    rfl
  have hS2_sum : ∑ a ∈ S2, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) =
      ((2 : ℝ) ^ n - (2 : ℝ) ^ r) * ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ r) := by
    have hpt : ∀ a ∈ S2, (firstNonlinearity F (deriv a (evenNihoFunc F r)) : ℝ) =
        (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ r := fun a ha ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S2, SFr] at ha
      rw [(firstNonlinearity_deriv_evenNihoFunc_odd hr hodd a).2 ha]
      have hdiv_r : n / 2 = r := by change Module.finrank (ZMod 2) F / 2 = r; omega
      have hle : n / 2 ≤ n - 1 := by omega
      rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos hle), hdiv_r]
      push_cast
      rfl
    have hle_nr : 2 ^ r ≤ 2 ^ n :=
      Nat.pow_le_pow_right two_pos (by change r ≤ Module.finrank (ZMod 2) F; omega)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hS2_card, Nat.cast_sub hle_nr]
    push_cast
    rfl
  rw [hsplit_sum, hS1_sum, hS2_sum]
  set u : ℝ := (2 : ℝ) ^ ((r : ℝ) / 2)
  set s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_rpow : s = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
  have hu2 : (2 : ℝ) ^ r = u ^ 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_natCast u 2, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hu4 : (2 : ℝ) ^ n = u ^ 4 := by
    have hn_eq : n = 2 * r := hr
    rw [hn_eq, ← Real.rpow_natCast (2 : ℝ) (2 * r), ← Real.rpow_natCast u 4,
      ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hu4_half : (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) * u ^ 4 := by
    have : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    linarith [hu4]
  have hu8 : (2 : ℝ) ^ (2 * n) = u ^ 8 := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n), ← Real.rpow_natCast u 8,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    have hn_eq : n = 2 * r := hr
    rw [hn_eq]; push_cast; ring
  have hu3 : (2 : ℝ) ^ (((3 : ℝ) * r - 1) / 2) = (1 / s) * u ^ 3 := by
    rw [one_div_mul_eq_div, eq_div_iff hs_pos.ne', ← Real.rpow_natCast u 3,
      ← Real.rpow_mul (by norm_num), hs_rpow, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have h1_term : (2 : ℝ) ^ ((3 : ℝ) * n / 2 + 1) = 2 * u ^ 6 := by
    have hn_eq : n = 2 * r := hr
    have hr6 : u ^ 6 = (2 : ℝ) ^ ((r : ℝ) / 2 * 6) := by
      rw [← Real.rpow_natCast u 6, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr6, show (2 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 2 * 6) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 2 * 6) by rw [Real.rpow_one],
      ← Real.rpow_add (by norm_num)]
    congr 1; rw [hn_eq]; push_cast; ring
  have h2_term : (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) = s * u ^ 5 := by
    have hn_eq : n = 2 * r := hr
    have hr5 : u ^ 5 = (2 : ℝ) ^ ((r : ℝ) / 2 * 5) := by
      rw [← Real.rpow_natCast u 5, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr5, hs_rpow, ← Real.rpow_add (by norm_num)]
    congr 1; rw [hn_eq]; push_cast; ring
  have h3_term : (2 : ℝ) ^ ((3 : ℝ) * n / 4 + 1 / 2) = s * u ^ 3 := by
    have hn_eq : n = 2 * r := hr
    have hr3 : u ^ 3 = (2 : ℝ) ^ ((r : ℝ) / 2 * 3) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr3, hs_rpow, ← Real.rpow_add (by norm_num)]
    congr 1; rw [hn_eq]; push_cast; ring
  have hs2 : 2 * (1 / s) = s := by
    rw [mul_one_div, div_eq_iff hs_pos.ne', ← sq, hs_sq]
  rw [hu8, hu2, hu4, hu4_half, hu3, h1_term, h2_term, h3_term]
  calc
    u ^ 8 - 2 * ((u ^ 2 - 1) * (1 / 2 * u ^ 4 - 1 / s * u ^ 3) +
        (u ^ 4 - u ^ 2) * (1 / 2 * u ^ 4 - u ^ 2))
        = u ^ 8 - (u ^ 2 - 1) * (u ^ 4 - 2 * (1 / s) * u ^ 3) -
            (u ^ 4 - u ^ 2) * (u ^ 4 - 2 * u ^ 2) := by ring
    _ = u ^ 8 - (u ^ 2 - 1) * (u ^ 4 - s * u ^ 3) -
          (u ^ 4 - u ^ 2) * (u ^ 4 - 2 * u ^ 2) := by rw [hs2]
    _ = 2 * u ^ 6 + s * u ^ 5 - u ^ 4 - s * u ^ 3 := by ring

/-- `Theorem \ref{theorem_2}` (even `r` case, `main.tex:389, 1031-1044`):
for $f(x) = \mathrm{tr}_n(x^{2^r + 3})$ with $n = 2r$ and $r$ even ($r \ge 2$). -/
theorem nonlinearityOrder_two_evenNihoFunc_even {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (heven : Even r) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (evenNihoFunc F r) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((3 : ℝ) / 2 * n + 1) +
          (1 / 3 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) / 4 * n + 2) - (2 : ℝ) ^ n -
          (1 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 4 * n + 2)) := by
  classical
  intro n
  rcases heven with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by
    have hpos : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
    omega
  have heven : Even (m + m) := ⟨m, rfl⟩
  have hlower := lower_nonlinearity_of_deriv (by omega : (1 : ℤ) ≤ 2) (evenNihoFunc F (m + m))
  change (nonlinearityOrder F 2 (evenNihoFunc F (m + m)) : ℝ) ≥
    (2 : ℝ) ^ (n - 1) - (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (2 * n) -
      2 * ∑ a : F, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ)) at hlower
  refine hlower.trans_eq' ?_
  refine congrArg (fun t : ℝ ↦ (2 : ℝ) ^ (n - 1) - (1 / 2 : ℝ) * Real.sqrt t) ?_
  set SFr : Finset F :=
    Finset.univ.filter fun a : F ↦ a ∈ IntermediateField.frobeniusPow (ZMod 2) F (m + m)
  set SFr0 : Finset F := SFr.erase 0
  set SG : Finset F := Finset.univ.filter fun a : F ↦ a ∈ evenNihoCubes F (m + m)
  set Sng : Finset F := SFr0 \ SG
  set S2 : Finset F := Finset.univ \ SFr
  have h0Fr : (0 : F) ∈ SFr := by simp [SFr]
  have hSG_sub : SG ⊆ SFr0 := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_evenNihoCubes_iff, SG] at ha
    exact Finset.mem_erase.mpr ⟨ha.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩⟩
  have hSFr_card : #SFr = 2 ^ (m + m) := card_filter_frobeniusPow hr
  have hSFr0_card : #SFr0 = 2 ^ (m + m) - 1 := by
    rw [Finset.card_erase_of_mem h0Fr, hSFr_card]
  have hSG_card_3 : 3 * (#SG : ℝ) = (2 : ℝ) ^ (m + m) - 1 := by
    have hc := natCard_evenNihoCubes hr heven
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    change #SG = (2 ^ (m + m) - 1) / 3 at hc
    have hdvd : 3 ∣ 2 ^ (m + m) - 1 := three_dvd_two_pow_sub_one_of_even heven
    have hmul : 3 * #SG = 2 ^ (m + m) - 1 := by
      rw [hc]
      exact Nat.mul_div_cancel' hdvd
    have hcast : ((3 * #SG : ℕ) : ℝ) = ((2 ^ (m + m) - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ two_pos)] at hcast
    push_cast at hcast
    exact hcast
  have hSng_card_3 : 3 * (#Sng : ℝ) = 2 * ((2 : ℝ) ^ (m + m) - 1) := by
    have hsub : #Sng = #SFr0 - #SG := Finset.card_sdiff_of_subset hSG_sub
    have hle : #SG ≤ #SFr0 := Finset.card_le_card hSG_sub
    have hcast : (#Sng : ℝ) = (#SFr0 : ℝ) - (#SG : ℝ) := by
      rw [hsub, Nat.cast_sub hle]
    have hSFr0_real : (#SFr0 : ℝ) = (2 : ℝ) ^ (m + m) - 1 := by
      rw [hSFr0_card, Nat.cast_sub (Nat.one_le_pow _ _ two_pos)]
      push_cast
      rfl
    linarith
  have hS2_card : #S2 = 2 ^ n - 2 ^ (m + m) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ SFr), Finset.card_univ,
      BooleanFunction.card_eq_two_pow_finrank, hSFr_card]
  have hsplit_sum : ∑ a : F, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) =
      ∑ a ∈ SG, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) +
        ∑ a ∈ Sng, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) +
        ∑ a ∈ S2, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) := by
    let g : F → ℝ := fun a ↦ (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ)
    have hpart1 : ∑ a : F, g a = ∑ a ∈ SFr, g a + ∑ a ∈ S2, g a := by
      rw [add_comm]
      exact (Finset.sum_sdiff (f := g) (Finset.subset_univ SFr)).symm
    have hpart0 : ∑ a ∈ SFr, g a = g 0 + ∑ a ∈ SFr0, g a :=
      (Finset.add_sum_erase SFr g h0Fr).symm
    have hpartG : ∑ a ∈ SFr0, g a = ∑ a ∈ SG, g a + ∑ a ∈ Sng, g a := by
      rw [add_comm]
      exact (Finset.sum_sdiff (f := g) hSG_sub).symm
    change ∑ a : F, g a = ∑ a ∈ SG, g a + ∑ a ∈ Sng, g a + ∑ a ∈ S2, g a
    rw [hpart1, hpart0]
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [firstNonlinearity_deriv_zero, Nat.cast_zero]
    rw [hg0, zero_add, hpartG]
  have hSG_sum : ∑ a ∈ SG, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) =
      (#SG : ℝ) * ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (3 * m)) := by
    have hpt : ∀ a ∈ SG, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) =
        (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (3 * m) := fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SG] at ha
      rw [(firstNonlinearity_deriv_evenNihoFunc_even hr heven a).1 ha]
      have hdiv : (n + (m + m)) / 2 = 3 * m := by
        change (Module.finrank (ZMod 2) F + (m + m)) / 2 = 3 * m; omega
      have hle : (n + (m + m)) / 2 ≤ n - 1 := by
        change (Module.finrank (ZMod 2) F + (m + m)) / 2 ≤ Module.finrank (ZMod 2) F - 1; omega
      rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos hle), hdiv]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hSng_sum : ∑ a ∈ Sng, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) =
      (#Sng : ℝ) * ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (3 * m - 1)) := by
    have hpt : ∀ a ∈ Sng, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) =
        (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (3 * m - 1) := fun a ha ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, Sng, SFr0, SFr, SG] at ha
      rw [(firstNonlinearity_deriv_evenNihoFunc_even hr heven a).2.1 ⟨ha.1.2, ha.1.1, ha.2⟩]
      have hdiv : (n + (m + m)) / 2 - 1 = 3 * m - 1 := by
        change (Module.finrank (ZMod 2) F + (m + m)) / 2 - 1 = 3 * m - 1; omega
      have hle : (n + (m + m)) / 2 - 1 ≤ n - 1 := by
        change (Module.finrank (ZMod 2) F + (m + m)) / 2 - 1 ≤ Module.finrank (ZMod 2) F - 1
        omega
      rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos hle), hdiv]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hS2_sum : ∑ a ∈ S2, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) =
      ((2 : ℝ) ^ n - (2 : ℝ) ^ (m + m)) * ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (m + m)) := by
    have hpt : ∀ a ∈ S2, (firstNonlinearity F (deriv a (evenNihoFunc F (m + m))) : ℝ) =
        (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (m + m) := fun a ha ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S2, SFr] at ha
      rw [(firstNonlinearity_deriv_evenNihoFunc_even hr heven a).2.2 ha]
      have hdiv : n / 2 = m + m := by change Module.finrank (ZMod 2) F / 2 = m + m; omega
      have hle : n / 2 ≤ n - 1 := by omega
      rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos hle), hdiv]
      push_cast
      rfl
    have hle_nr : 2 ^ (m + m) ≤ 2 ^ n := by
      apply Nat.pow_le_pow_right two_pos
      change m + m ≤ Module.finrank (ZMod 2) F
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hS2_card, Nat.cast_sub hle_nr]
    push_cast
    rfl
  rw [hsplit_sum, hSG_sum, hSng_sum, hS2_sum]
  set v : ℝ := (2 : ℝ) ^ m
  have hv2 : (2 : ℝ) ^ (m + m) = v ^ 2 := by rw [pow_add, ← sq]
  have hv3 : (2 : ℝ) ^ (3 * m) = v ^ 3 := by rw [mul_comm 3 m, pow_mul]
  have hv3_half : (2 : ℝ) ^ (3 * m - 1) = (1 / 2 : ℝ) * v ^ 3 := by
    have : (2 : ℝ) * (2 : ℝ) ^ (3 * m - 1) = (2 : ℝ) ^ (3 * m) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 3 * m)]
    linarith [hv3]
  have hn_eq : n = 4 * m := by change Module.finrank (ZMod 2) F = 4 * m; omega
  have hv4 : (2 : ℝ) ^ n = v ^ 4 := by rw [hn_eq, mul_comm 4 m, pow_mul]
  have hv4_half : (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) * v ^ 4 := by
    have : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    linarith [hv4]
  have hv8 : (2 : ℝ) ^ (2 * n) = v ^ 8 := by
    rw [hn_eq, show 2 * (4 * m) = m * 8 by ring, pow_mul]
  have h1_term : (2 : ℝ) ^ ((3 : ℝ) / 2 * n + 1) = 2 * v ^ 6 := by
    have hv6 : v ^ 6 = (2 : ℝ) ^ ((m : ℝ) * 6) := by
      rw [show v = (2 : ℝ) ^ m from rfl, ← pow_mul, ← Real.rpow_natCast]
      push_cast; rfl
    rw [hv6, show (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) * 6) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((m : ℝ) * 6) by rw [Real.rpow_one],
      ← Real.rpow_add (by norm_num)]
    congr 1; rw [hn_eq]; push_cast; ring
  have h2_term : (2 : ℝ) ^ ((5 : ℝ) / 4 * n + 2) = 4 * v ^ 5 := by
    have hv5 : v ^ 5 = (2 : ℝ) ^ ((m : ℝ) * 5) := by
      rw [show v = (2 : ℝ) ^ m from rfl, ← pow_mul, ← Real.rpow_natCast]
      push_cast; rfl
    have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hv5, h42, ← Real.rpow_add (by norm_num)]
    congr 1; rw [hn_eq]; push_cast; ring
  have h3_term : (2 : ℝ) ^ ((3 : ℝ) / 4 * n + 2) = 4 * v ^ 3 := by
    have hv3' : v ^ 3 = (2 : ℝ) ^ ((m : ℝ) * 3) := by
      rw [show v = (2 : ℝ) ^ m from rfl, ← pow_mul, ← Real.rpow_natCast]
      push_cast; rfl
    have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hv3', h42, ← Real.rpow_add (by norm_num)]
    congr 1; rw [hn_eq]; push_cast; ring
  have hSG_val : (#SG : ℝ) = (v ^ 2 - 1) / 3 := by linarith [hv2, hSG_card_3]
  have hSng_val : (#Sng : ℝ) = 2 * (v ^ 2 - 1) / 3 := by linarith [hv2, hSng_card_3]
  rw [hv8, hv2, hv3, hv3_half, hv4, hv4_half, h1_term, h2_term, h3_term, hSG_val, hSng_val]
  ring

/-- `Theorem \ref{theorem_2}` (`main.tex:383-393`): combined lower bound on $\mathrm{nl}_2(f)$ for
$f(x) = \mathrm{tr}_n(x^{2^r + 3})$ with $n = 2r$ ($r \ge 1$). -/
theorem nonlinearityOrder_two_evenNihoFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) :
    let n := Module.finrank (ZMod 2) F
    (Odd r →
      (nonlinearityOrder F 2 (evenNihoFunc F r) : ℝ) ≥
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((3 : ℝ) * n / 2 + 1) +
            (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) - (2 : ℝ) ^ n -
            (2 : ℝ) ^ ((3 : ℝ) * n / 4 + 1 / 2))) ∧
    (Even r →
      (nonlinearityOrder F 2 (evenNihoFunc F r) : ℝ) ≥
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((3 : ℝ) / 2 * n + 1) +
            (1 / 3 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) / 4 * n + 2) - (2 : ℝ) ^ n -
            (1 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 4 * n + 2))) :=
  ⟨fun hodd ↦ nonlinearityOrder_two_evenNihoFunc_odd hr hodd,
   fun heven ↦ nonlinearityOrder_two_evenNihoFunc_even hr heven⟩

/-- Asymptotic form of `Theorem \ref{theorem_2}` (`main.tex:391, 1029, 1043`):
$\mathrm{nl}_2(f) \ge 2^{n-1} - 2^{\frac{3n}{4}-\frac{1}{2}} - \frac{1}{2}\cdot 2^{\frac{n}{2}}$.
-/
theorem nonlinearityOrder_two_evenNihoFunc_ge_sub_two_pow {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (evenNihoFunc F r) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((3 : ℝ) * n / 4 - 1 / 2) -
        (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  intro n
  set A : ℝ := (2 : ℝ) ^ ((3 : ℝ) * n / 4 + 1 / 2)
  set B : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2)
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hA_half : A / 2 = (2 : ℝ) ^ ((3 : ℝ) * n / 4 - 1 / 2) := by
    rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hA2 : A ^ 2 = (2 : ℝ) ^ ((3 : ℝ) * n / 2 + 1) := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hAB : 2 * A * B = 2 * (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2; ring
  have hodd_even := Nat.even_or_odd r
  rcases hodd_even with heven | hodd
  · have hlb := nonlinearityOrder_two_evenNihoFunc_even hr heven
    have hrad : (2 : ℝ) ^ ((3 : ℝ) / 2 * n + 1) +
        (1 / 3 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) / 4 * n + 2) - (2 : ℝ) ^ n -
        (1 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 4 * n + 2) ≤ (A + B) ^ 2 := by
      have hterm1 : (2 : ℝ) ^ ((3 : ℝ) / 2 * n + 1) = A ^ 2 := by
        rw [hA2]; congr 1; ring
      have hterm2 : (1 / 3 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) / 4 * n + 2) ≤ 2 * A * B := by
        have hrew : (2 : ℝ) ^ ((5 : ℝ) / 4 * n + 2) =
            (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; ring
        have hsqrt8 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
          have hs : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
            rw [Real.sqrt_eq_rpow,
              show (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) =
                (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add (by norm_num)]
            norm_num
          have h2le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          linarith
        rw [hAB, hrew]
        have hpos : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) := by positivity
        nlinarith
      have h2n : 0 ≤ (2 : ℝ) ^ n := by positivity
      have h2t : 0 ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 4 * n + 2) := by positivity
      have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
      nlinarith
    have hsqrt : Real.sqrt ((2 : ℝ) ^ ((3 : ℝ) / 2 * n + 1) +
        (1 / 3 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) / 4 * n + 2) - (2 : ℝ) ^ n -
        (1 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 4 * n + 2)) ≤ A + B :=
      (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (add_nonneg hA_nonneg hB_nonneg))
    linarith [hA_half]
  · have hlb := nonlinearityOrder_two_evenNihoFunc_odd hr hodd
    have hrad : (2 : ℝ) ^ ((3 : ℝ) * n / 2 + 1) +
        (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) - (2 : ℝ) ^ n -
        (2 : ℝ) ^ ((3 : ℝ) * n / 4 + 1 / 2) ≤ (A + B) ^ 2 := by
      have h2n : 0 ≤ (2 : ℝ) ^ n := by positivity
      have h2t : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) * n / 4 + 1 / 2) := by positivity
      have hpos : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) := by positivity
      have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
      linarith [hA2, hAB]
    have hsqrt : Real.sqrt ((2 : ℝ) ^ ((3 : ℝ) * n / 2 + 1) +
        (2 : ℝ) ^ ((5 : ℝ) * n / 4 + 1 / 2) - (2 : ℝ) ^ n -
        (2 : ℝ) ^ ((3 : ℝ) * n / 4 + 1 / 2)) ≤ A + B :=
      (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (add_nonneg hA_nonneg hB_nonneg))
    linarith [hA_half]

end SecondOrderLowerBound

end Papers.arxiv_2309_11229
