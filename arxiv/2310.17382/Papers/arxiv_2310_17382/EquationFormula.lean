module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "Formulae for the number
   of non-negative integer solutions of linear Diophantine equation and inequality",
   arXiv:2310.17382 (v1), https://arxiv.org/abs/2310.17382v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Denumerant.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.NumberTheory.Denumerant.Asymptotics

/-!
# Residue-Box Rising-Factorial Formulae for Linear Diophantine Equations and Inequalities

This module formalizes the first part of Eteri Samsonadze, *Formulae for the number of
non-negative integer solutions of linear Diophantine equation and inequality*, arXiv:2310.17382v1
(*Proc. Tbilisi State University* **239** (1983), 36–42), under standard Lean axioms.

For positive integer weights $a_1, \dots, a_n$, target $b \in \mathbb{N}$, positive common multiple
$M$ (in particular $M = \mathrm{lcm}(a_1, \dots, a_n)$), and $d_i = M / a_i$, Euclidean division
$x_i = d_i q_i + t_i$ ($0 \le t_i < d_i$) expresses the linear denumerant $P(b)$ as the sum over
$\prod_{i=1}^n \{0, \dots, d_i - 1\}$ of $C(f(t_1, \dots, t_n) + 1, n - 1)$, where
$f(t_1, \dots, t_n) = \frac{1}{M}(b - \sum_{i=1}^n a_i t_i)$ and $C(k, l)$ is the truncated
rising-factorial coefficient. Introducing a slack variable $x_{n+1} \ge 0$ yields the companion
formula for the number $Q(b)$ of non-negative integer solutions to $\sum_{i=1}^n a_i x_i \le b$.

## Main declarations

- `IsPosNatRat`, `risingCoeff`, `risingCoeff_intCast_eq_truncChoose`, `blockQuotient`,
  `isPosNatRat_blockQuotient_add_one_iff`, `ncard_natEqSol_eq_linearDenumerant`.
- `kroneckerSym`, `linearDenumerant_eq_tsum_kroneckerSym`, `tsum_kroneckerSym_eq_tsum_sum_range`,
  `unitSumCount`, `linearDenumerant_eq_sum_unitSumCount_of_dvd`, `sum_Icc_risingProd_eq`,
  `unitSumCount_natCast_eq_risingProd`, `unitSumCount_eq_risingCoeff`.
- `linearDenumerant_eq_sum_risingCoeff_of_dvd`, `linearDenumerant_eq_sum_risingCoeff`,
  `card_residueBox_eq_prod`, `blockQuotient_nonneg_of_ge`, `blockQuotient_neg_at_top_corner_of_lt`.
- `ineqDenumerantSet`, `ineqDenumerant`, `ineqSlackEquiv`,
  `ineqDenumerant_eq_linearDenumerant_snoc_one`, `ineqBlockQuotient`,
  `ineqDenumerant_eq_sum_risingCoeff_of_dvd`, `ineqDenumerant_eq_sum_risingCoeff`.

## Source correspondence

- `main.tex`, lines 61–82: Equation (1) (typo $n \ge a$ for
  $n \ge 1$ on line 67) and Formula (2) (`ncard_natEqSol_eq_linearDenumerant`, `IsPosNatRat`,
  `risingCoeff`, `blockQuotient`, `linearDenumerant_eq_sum_risingCoeff`).
- `main.tex`, lines 83–112: Equation (3)
  (`summable_kroneckerSym_linear`, `linearDenumerant_eq_tsum_kroneckerSym`), line 91 Kronecker
  splitting (missing `\delta` on RHS in TeX; `tsum_kroneckerSym_eq_tsum_sum_range`), Equation (4)
  (duplicated $\sum_{t_n=0}^{d_n-1}$ in TeX; `unitSumCount`,
  `linearDenumerant_eq_sum_unitSumCount_of_dvd`, `linearDenumerant_eq_sum_unitSumCount`), line 106
  Gelfond identity (`mul_sum_Icc_risingProd_nat`, `sum_Icc_risingProd_eq`), and Equation (5)
  (`unitSumCount_natCast_eq_risingProd`, `unitSumCount_eq_risingCoeff`).
- `main.tex`, line 117 remarks: `card_residueBox_eq_prod`,
  `sum_le_mul_of_dvd`, `blockQuotient_nonneg_of_ge`, `blockQuotient_lcm_nonneg_of_ge`,
  `blockQuotient_neg_at_top_corner_of_lt`, `linearDenumerant_eq_sum_risingCoeff_of_dvd`.
- `main.tex`, lines 119–131: slack-variable reduction and
  Formula (6) (`ineqDenumerantSet`, `ineqDenumerant`, `ineqSlackEquiv`,
  `ineqDenumerant_eq_linearDenumerant_snoc_one`, `ineqBlockQuotient`,
  `ineqDenumerant_eq_sum_risingCoeff_of_dvd`, `ineqDenumerant_eq_sum_risingCoeff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_17382

/-! ### Rational rising-factorial coefficients and residue-block quotients -/

/-- Predicate expressing that a rational number `k : ℚ` is a positive natural number
(`k ∈ {1, 2, 3, ...}`). -/
def IsPosNatRat (k : ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ k = (m : ℚ)

/-- Definitional characterization of `IsPosNatRat`. -/
@[grind =]
theorem isPosNatRat_iff (k : ℚ) : IsPosNatRat k ↔ ∃ m : ℕ, 0 < m ∧ k = (m : ℚ) := Iff.rfl

/-- Characterization of `IsPosNatRat k` by unit denominator and positive numerator. -/
theorem isPosNatRat_iff_den_eq_one_and_num_pos (k : ℚ) :
    IsPosNatRat k ↔ k.den = 1 ∧ 0 < k.num := by
  rw [isPosNatRat_iff]
  refine ⟨fun ⟨m, hm, hm_eq⟩ ↦ ⟨hm_eq ▸ Rat.den_natCast m, by simpa [hm_eq] using hm⟩,
    fun ⟨hden, hnum⟩ ↦ ⟨k.num.toNat, Int.pos_iff_toNat_pos.mp hnum, ?_⟩⟩
  have hk := Rat.num_div_den k; rw [hden, Nat.cast_one, div_one] at hk
  exact hk.symm.trans (by rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le])

/-- Decidability of `IsPosNatRat` on `ℚ`. -/
instance instDecidablePredIsPosNatRat : DecidablePred IsPosNatRat := fun k ↦
  decidable_of_iff _ (isPosNatRat_iff_den_eq_one_and_num_pos k).symm

/-- A cast natural number `(m : ℚ)` satisfies `IsPosNatRat` if and only if `0 < m`. -/
@[simp]
theorem isPosNatRat_natCast_iff (m : ℕ) : IsPosNatRat (m : ℚ) ↔ 0 < m := by
  rw [isPosNatRat_iff]
  exact ⟨fun ⟨_, hm', heq⟩ ↦ Nat.cast_injective heq ▸ hm', fun hm ↦ ⟨m, hm, rfl⟩⟩

/-- Every shifted natural cast `(m : ℚ) + 1` is a positive natural rational. -/
@[simp]
theorem isPosNatRat_natCast_add_one (m : ℕ) : IsPosNatRat ((m : ℚ) + 1) :=
  ⟨m + 1, Nat.succ_pos m, by push_cast; rfl⟩

/-- No non-positive rational satisfies `IsPosNatRat`. -/
theorem not_isPosNatRat_of_le_zero {k : ℚ} (hk : k ≤ 0) : ¬ IsPosNatRat k := by
  rintro ⟨m, hm, rfl⟩; linarith [Nat.cast_pos (α := ℚ).mpr hm]

/-- Truncated rational rising-factorial coefficient: `(l ! : ℚ)⁻¹ * ∏ j ∈ Finset.range l, (k + j)`
when `k` is a positive natural number (`IsPosNatRat k`), and `0` otherwise. -/
def risingCoeff (k : ℚ) (l : ℕ) : ℚ :=
  if IsPosNatRat k then ((l.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range l, (k + (j : ℚ)) else 0

/-- Definitional expansion of `risingCoeff`. -/
theorem risingCoeff_def (k : ℚ) (l : ℕ) :
    risingCoeff k l =
      if IsPosNatRat k then ((l.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range l, (k + (j : ℚ))
      else 0 := rfl

/-- Evaluation of `risingCoeff k l` when `IsPosNatRat k` holds. -/
@[simp]
theorem risingCoeff_of_isPosNatRat {k : ℚ} (hk : IsPosNatRat k) (l : ℕ) :
    risingCoeff k l = ((l.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range l, (k + (j : ℚ)) :=
  ite_eq_left hk

/-- Vanishing of `risingCoeff k l` when `IsPosNatRat k` fails. -/
@[simp]
theorem risingCoeff_of_not_isPosNatRat {k : ℚ} (hk : ¬ IsPosNatRat k) (l : ℕ) :
    risingCoeff k l = 0 :=
  ite_eq_right hk

/-- Vanishing of `risingCoeff k l` for non-positive `k ≤ 0`. -/
theorem risingCoeff_of_le_zero {k : ℚ} (hk : k ≤ 0) (l : ℕ) : risingCoeff k l = 0 :=
  risingCoeff_of_not_isPosNatRat (not_isPosNatRat_of_le_zero hk) l

/-- At length `0`, `risingCoeff k 0 = 1` whenever `IsPosNatRat k` holds. -/
theorem risingCoeff_zero_right {k : ℚ} (hk : IsPosNatRat k) : risingCoeff k 0 = 1 := by
  simp [risingCoeff_of_isPosNatRat hk]

private lemma prod_range_add_one_eq_factorial_mul_choose (m : ℕ) :
    ∀ l : ℕ, ∏ j ∈ Finset.range l, (m + 1 + j) = l.factorial * (m + l).choose l
  | 0 => by simp
  | l + 1 => by
    rw [Finset.prod_range_succ, prod_range_add_one_eq_factorial_mul_choose m l, Nat.factorial_succ,
      show m + (l + 1) = m + l + 1 by omega]
    nlinarith [Nat.add_one_mul_choose_eq (m + l) l]

/-- At `k = (m : ℚ) + 1`, `risingCoeff ((m : ℚ) + 1) l` equals `((m + l).choose l : ℚ)`. -/
theorem risingCoeff_natCast_add_one_eq_choose (m l : ℕ) :
    risingCoeff ((m : ℚ) + 1) l = ((m + l).choose l : ℚ) := by
  rw [risingCoeff_of_isPosNatRat (isPosNatRat_natCast_add_one m)]
  have hcast : (∏ j ∈ Finset.range l, ((m : ℚ) + 1 + (j : ℚ))) =
      ((∏ j ∈ Finset.range l, (m + 1 + j) : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast, prod_range_add_one_eq_factorial_mul_choose m l, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero l), one_mul]

/-- Exact agreement of `risingCoeff (z : ℚ) l` with `(Nat.truncChoose (z + l - 1) l : ℚ)` for
every integer `z : ℤ` and `l : ℕ`. -/
theorem risingCoeff_intCast_eq_truncChoose (z : ℤ) (l : ℕ) :
    risingCoeff (z : ℚ) l = (Nat.truncChoose (z + (l : ℤ) - 1) l : ℚ) := by
  rcases le_or_gt z 0 with hz | hz
  · rw [risingCoeff_of_le_zero (by exact_mod_cast hz), Nat.truncChoose_of_lt (by omega),
      Nat.cast_zero]
  · let m : ℕ := (z - 1).toNat
    have hz_eq : z = (m : ℤ) + 1 := by linarith [Int.toNat_of_nonneg (a := z - 1) (by omega)]
    rw [show (z : ℚ) = (m : ℚ) + 1 by rw [hz_eq]; push_cast; rfl,
      risingCoeff_natCast_add_one_eq_choose, Nat.truncChoose_of_le (by omega),
      show (z + (l : ℤ) - 1).toNat = m + l by omega]

/-- Residue-block quotient `(M : ℚ)⁻¹ * (b - ∑ i, a i * t i)` associated with modulus `M`,
weights `a`, target `b`, and residue tuple `t`. -/
def blockQuotient {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (b : ℕ) (t : Fin n → ℕ) : ℚ :=
  ((M : ℚ)⁻¹) * ((b : ℚ) - ∑ i, (a i : ℚ) * (t i : ℚ))

/-- Definitional expansion of `blockQuotient`. -/
theorem blockQuotient_def {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (b : ℕ) (t : Fin n → ℕ) :
    blockQuotient M a b t = ((M : ℚ)⁻¹) * ((b : ℚ) - ∑ i, (a i : ℚ) * (t i : ℚ)) := rfl

/-- For `0 < M`, `blockQuotient M a b t + 1` is a positive natural rational if and only if
`M` divides `b - ∑ i, a i * t i` in `ℤ` and `∑ i, a i * t i ≤ b`. -/
theorem isPosNatRat_blockQuotient_add_one_iff {n M : ℕ} (hM : 0 < M) (a : Fin n → ℕ) (b : ℕ)
    (t : Fin n → ℕ) :
    IsPosNatRat (blockQuotient M a b t + 1) ↔
      ((M : ℤ) ∣ ((b : ℤ) - ∑ i, (a i : ℤ) * (t i : ℤ))) ∧ ∑ i, a i * t i ≤ b := by
  let S : ℕ := ∑ i, a i * t i
  have hS_int : ∑ i, (a i : ℤ) * (t i : ℤ) = (S : ℤ) := by simp [S, Nat.cast_sum, Nat.cast_mul]
  have hS_rat : ∑ i, (a i : ℚ) * (t i : ℚ) = (S : ℚ) := by simp [S, Nat.cast_sum, Nat.cast_mul]
  have hMq_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [isPosNatRat_iff, blockQuotient_def, hS_int, hS_rat]
  refine ⟨fun ⟨m, hm, heq⟩ ↦ ?_, fun ⟨⟨q, hq⟩, hle⟩ ↦ ?_⟩
  · have h1 := congrArg ((M : ℚ) * ·) heq
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hMq_ne, one_mul, mul_one] at h1
    have hint : (b : ℤ) - (S : ℤ) = (M : ℤ) * ((m : ℤ) - 1) := by
      exact_mod_cast (by linarith : (b : ℚ) - (S : ℚ) = (M : ℚ) * ((m : ℚ) - 1))
    have hnn : 0 ≤ (M : ℤ) * ((m : ℤ) - 1) := mul_nonneg (Nat.cast_nonneg M) (by omega)
    exact ⟨⟨(m : ℤ) - 1, hint⟩, by omega⟩
  · have hq_nn : 0 ≤ q := nonneg_of_mul_nonneg_right (by omega : 0 ≤ (M : ℤ) * q) (by positivity)
    refine ⟨q.toNat + 1, Nat.succ_pos _, ?_⟩
    rw [show (b : ℚ) - (S : ℚ) = (M : ℚ) * (q : ℚ) by exact_mod_cast hq, ← mul_assoc,
      inv_mul_cancel₀ hMq_ne, one_mul, Nat.cast_add, Nat.cast_one, ← Int.cast_natCast,
      Int.toNat_of_nonneg hq_nn]

/-- Compatibility of the pure-`ℕ` equation solution count `{x | ∑ i, a i * x i = b}.ncard`
with `Nat.linearDenumerant a (b : ℤ)`. -/
theorem ncard_natEqSol_eq_linearDenumerant {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    {x : Fin n → ℕ | ∑ i, a i * x i = b}.ncard = Nat.linearDenumerant a (b : ℤ) := by
  rw [Nat.linearDenumerant_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq, Nat.mem_linearDenumerantSet_iff]
  exact_mod_cast Iff.rfl

/-! ### Kronecker symbol, unit-sum count, and Gelfond's rising-factorial sum -/

/-- Decidable Kronecker delta symbol taking values `1` when `x = y` and `0` when `x ≠ y`. -/
def kroneckerSym {α : Type*} [DecidableEq α] (x y : α) : ℕ :=
  if x = y then 1 else 0

/-- Definitional expansion of `kroneckerSym`. -/
theorem kroneckerSym_def {α : Type*} [DecidableEq α] (x y : α) :
    kroneckerSym x y = if x = y then 1 else 0 := rfl

/-- Diagonal evaluation `kroneckerSym x x = 1`. -/
@[simp]
theorem kroneckerSym_self {α : Type*} [DecidableEq α] (x : α) : kroneckerSym x x = 1 :=
  ite_eq_left rfl

/-- Off-diagonal evaluation `kroneckerSym x y = 0` when `x ≠ y`. -/
theorem kroneckerSym_of_ne {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    kroneckerSym x y = 0 :=
  ite_eq_right h

/-- Summability of `x ↦ kroneckerSym (∑ i, a i * x i) b` over `Fin n → ℕ` for positive `a i`. -/
theorem summable_kroneckerSym_linear {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) (b : ℕ) :
    Summable (fun x : Fin n → ℕ ↦ kroneckerSym (∑ i, a i * x i) b) := by
  classical
  refine summable_of_ne_finset_zero (s := (Nat.finite_linearDenumerantSet ha (b : ℤ)).toFinset)
    fun x hx ↦ kroneckerSym_of_ne fun heq ↦ hx ?_
  rw [Set.Finite.mem_toFinset, Nat.mem_linearDenumerantSet_iff]; exact_mod_cast heq

/-- Infinite-sum Kronecker representation of `Nat.linearDenumerant a (b : ℤ)` for positive `a i`. -/
theorem linearDenumerant_eq_tsum_kroneckerSym {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (b : ℕ) :
    Nat.linearDenumerant a (b : ℤ) = ∑' x : Fin n → ℕ, kroneckerSym (∑ i, a i * x i) b := by
  classical
  let S := (Nat.finite_linearDenumerantSet ha (b : ℤ)).toFinset
  have hmem (x : Fin n → ℕ) : x ∈ S ↔ ∑ i, a i * x i = b := by
    rw [Set.Finite.mem_toFinset, Nat.mem_linearDenumerantSet_iff]; exact_mod_cast Iff.rfl
  rw [tsum_eq_sum (s := S) fun x hx ↦ kroneckerSym_of_ne (mt (hmem x).mpr hx),
    Finset.sum_congr rfl fun x hx ↦ by rw [(hmem x).mp hx, kroneckerSym_self], Finset.sum_const,
    smul_eq_mul, mul_one, Nat.linearDenumerant_def, ← Set.ncard_coe_finset S,
    Set.Finite.coe_toFinset]

/-- Euclidean division decomposition of the one-dimensional Kronecker series (`0 < d`). -/
theorem tsum_kroneckerSym_eq_tsum_sum_range {d : ℕ} (hd : 0 < d) (c : ℕ) :
    (∑' x : ℕ, kroneckerSym x c) =
      ∑' x : ℕ, ∑ t ∈ Finset.range d, kroneckerSym (d * x + t) c := by
  rw [tsum_eq_single c fun x hx ↦ kroneckerSym_of_ne hx, kroneckerSym_self]; symm
  rw [tsum_eq_single (c / d) fun x hx ↦ ?_]
  · rw [Finset.sum_eq_single (c % d) (fun t _ hne ↦ kroneckerSym_of_ne fun heq ↦ hne
      (by linarith [Nat.div_add_mod c d]))
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.mod_lt c hd)) hnot),
      Nat.div_add_mod, kroneckerSym_self]
  · refine Finset.sum_eq_zero fun t ht ↦ kroneckerSym_of_ne fun heq ↦ hx ?_
    rw [← heq, Nat.mul_add_div hd, Nat.div_eq_of_lt (Finset.mem_range.mp ht), add_zero]

/-- Number of tuples `x : Fin n → ℕ` whose coordinate sum equals a rational target `m : ℚ`. -/
noncomputable def unitSumCount (n : ℕ) (m : ℚ) : ℕ :=
  {x : Fin n → ℕ | (∑ i, (x i : ℚ)) = m}.ncard

/-- Definitional expansion of `unitSumCount`. -/
theorem unitSumCount_def (n : ℕ) (m : ℚ) :
    unitSumCount n m = {x : Fin n → ℕ | (∑ i, (x i : ℚ)) = m}.ncard := rfl

/-- Vanishing of `unitSumCount n m` when `m : ℚ` is not the cast of a natural number. -/
theorem unitSumCount_of_not_nonneg_int (n : ℕ) {m : ℚ} (hm : ¬ ∃ k : ℕ, m = (k : ℚ)) :
    unitSumCount n m = 0 := by
  have h : {x : Fin n → ℕ | (∑ i, (x i : ℚ)) = m} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hm ⟨∑ i, x i, by rw [← hx, Nat.cast_sum]⟩
  rw [unitSumCount_def, h, Set.ncard_empty]

/-- At `m : ℕ`, `unitSumCount n (m : ℚ)` agrees with `Nat.linearDenumerant (fun _ ↦ 1) (m : ℤ)`. -/
theorem unitSumCount_natCast_eq_linearDenumerant (n m : ℕ) :
    unitSumCount n (m : ℚ) = Nat.linearDenumerant (fun _ : Fin n ↦ 1) (m : ℤ) := by
  rw [unitSumCount_def, Nat.linearDenumerant_def]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, Nat.mem_linearDenumerantSet_iff, Nat.cast_one, one_mul]
  rw [← Nat.cast_sum (R := ℚ), ← Nat.cast_sum (R := ℤ)]
  exact ⟨fun h ↦ congrArg Nat.cast (Nat.cast_injective h),
    fun h ↦ congrArg Nat.cast (Int.ofNat.inj h)⟩

/-- Residue-box decomposition of `Nat.linearDenumerant a (b : ℤ)` in terms of `unitSumCount` and
`blockQuotient` for any positive common multiple `M` of `a`. -/
theorem linearDenumerant_eq_sum_unitSumCount_of_dvd {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {M : ℕ} (hM : 0 < M) (hdvd : ∀ i, a i ∣ M) (b : ℕ) :
    Nat.linearDenumerant a (b : ℤ) =
      ∑ t ∈ Fintype.piFinset (fun i ↦ Finset.range (M / a i)),
        unitSumCount n (blockQuotient M a b t) := by
  have hd_pos (i : Fin n) : 0 < M / a i := Nat.div_pos (Nat.le_of_dvd hM (hdvd i)) (ha i)
  have hda : (fun i ↦ (M / a i) * a i) = fun _ : Fin n ↦ M * 1 :=
    funext fun i ↦ by rw [mul_one]; exact Nat.div_mul_cancel (hdvd i)
  rw [Nat.linearDenumerant_eq_sum_bounded ha hd_pos (b : ℤ)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let c : ℤ := (b : ℤ) - ∑ i, (a i : ℤ) * (t i : ℤ)
  have hc_rat : (c : ℚ) = (b : ℚ) - ∑ i, (a i : ℚ) * (t i : ℚ) := by simp [c]
  have hMq_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [hda, Nat.linearDenumerant_smul_left hM (fun _ ↦ Nat.zero_lt_one)]
  change (if (M : ℤ) ∣ c then Nat.linearDenumerant (fun _ ↦ 1) (c / (M : ℤ)) else 0) =
    unitSumCount n (blockQuotient M a b t)
  split_ifs with hdvd_c
  · obtain ⟨q, hq⟩ := hdvd_c
    have hbq : blockQuotient M a b t = (q : ℚ) := by
      rw [blockQuotient_def, ← hc_rat, hq, Int.cast_mul, Int.cast_natCast, ← mul_assoc,
        inv_mul_cancel₀ hMq_ne, one_mul]
    rw [hq, mul_comm (M : ℤ) q, Int.mul_ediv_cancel _ (by exact_mod_cast hM.ne'), hbq]
    rcases lt_or_ge q 0 with hq_neg | hq_nonneg
    · rw [Nat.linearDenumerant_of_neg _ hq_neg]
      exact (unitSumCount_of_not_nonneg_int n fun ⟨k, hk⟩ ↦
        absurd (by exact_mod_cast hk : q = (k : ℤ)) (by omega)).symm
    · rw [← Int.toNat_of_nonneg hq_nonneg, Int.cast_natCast,
        unitSumCount_natCast_eq_linearDenumerant]
  · refine (unitSumCount_of_not_nonneg_int n fun ⟨k, hk⟩ ↦ hdvd_c ?_).symm
    have hmul : (c : ℚ) = (M : ℚ) * (k : ℚ) := by
      rw [blockQuotient_def, ← hc_rat] at hk
      calc (c : ℚ) = (M : ℚ) * ((M : ℚ)⁻¹ * (c : ℚ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hMq_ne, one_mul]
        _ = (M : ℚ) * (k : ℚ) := by rw [hk]
    exact ⟨(k : ℤ), by exact_mod_cast hmul⟩

/-- Residue-box decomposition of `Nat.linearDenumerant a (b : ℤ)` in terms of `unitSumCount` at
`M = Finset.univ.lcm a`. -/
theorem linearDenumerant_eq_sum_unitSumCount {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (b : ℕ) :
    Nat.linearDenumerant a (b : ℤ) =
      ∑ t ∈ Fintype.piFinset (fun i ↦ Finset.range (Finset.univ.lcm a / a i)),
        unitSumCount n (blockQuotient (Finset.univ.lcm a) a b t) :=
  linearDenumerant_eq_sum_unitSumCount_of_dvd ha
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (ha i).ne'))
    (fun i ↦ Finset.dvd_lcm (Finset.mem_univ i)) b

private lemma mul_sum_Icc_risingProd_aux (m : ℕ) :
    ∀ k : ℕ, (m + 1) * ∑ x ∈ Finset.Icc 1 k, (∏ j ∈ Finset.range m, (x + j)) =
      ∏ j ∈ Finset.range (m + 1), (k + j)
  | 0 => by
    rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty, mul_zero,
      Finset.prod_range_succ', add_zero, mul_zero]
  | k + 1 => by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, mul_sum_Icc_risingProd_aux m k]
    have h1 : (∏ j ∈ Finset.range (m + 1), (k + j)) = k * ∏ j ∈ Finset.range m, (k + 1 + j) := by
      rw [Finset.prod_range_succ', add_zero, mul_comm]
      exact congrArg (k * ·) (Finset.prod_congr rfl fun j _ ↦ by omega)
    have h2 : (∏ j ∈ Finset.range (m + 1), (k + 1 + j)) =
        (k + m + 1) * ∏ j ∈ Finset.range m, (k + 1 + j) := by
      rw [Finset.prod_range_succ, mul_comm]; congr 1; omega
    rw [h1, h2]; ring

/-- Natural-number form of Gelfond's rising-factorial summation identity over `1 ≤ x ≤ k`. -/
theorem mul_sum_Icc_risingProd_nat (k l : ℕ) :
    (l + 2) * ∑ x ∈ Finset.Icc 1 k, (∏ j ∈ Finset.range (l + 1), (x + j)) =
      ∏ j ∈ Finset.range (l + 2), (k + j) :=
  mul_sum_Icc_risingProd_aux (l + 1) k

/-- Rational form of Gelfond's rising-factorial summation identity over `1 ≤ x ≤ k`. -/
theorem sum_Icc_risingProd_eq (k l : ℕ) :
    (∑ x ∈ Finset.Icc 1 k, (∏ j ∈ Finset.range (l + 1), ((x : ℚ) + (j : ℚ)))) =
      ((l + 2 : ℚ)⁻¹) * ∏ j ∈ Finset.range (l + 2), ((k : ℚ) + (j : ℚ)) := by
  have hnat := congrArg (Nat.cast (R := ℚ)) (mul_sum_Icc_risingProd_nat k l); push_cast at hnat
  rw [← hnat, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private lemma unitSumCount_succ (n m : ℕ) :
    unitSumCount (n + 1) (m : ℚ) = ∑ c ∈ Finset.range (m + 1), unitSumCount n (c : ℚ) := by
  simp_rw [unitSumCount_natCast_eq_linearDenumerant]
  let B := (Nat.finite_linearDenumerantSet (a := fun _ : Fin (n + 1) ↦ 1)
    (fun _ ↦ Nat.zero_lt_one) (m : ℤ)).toFinset
  have hmem_B (x : Fin (n + 1) → ℕ) : x ∈ B ↔ ∑ i, x i = m := by
    rw [Set.Finite.mem_toFinset, Nat.mem_linearDenumerantSet_iff]
    simp only [Nat.cast_one, one_mul]; exact_mod_cast Iff.rfl
  let f : (Fin (n + 1) → ℕ) → ℕ := fun x ↦ ∑ i : Fin n, x i.castSucc
  have hmaps : ∀ x ∈ B, f x ∈ Finset.range (m + 1) := fun x hx ↦ by
    have hs := (hmem_B x).mp hx; rw [Fin.sum_univ_castSucc] at hs
    exact Finset.mem_range.mpr (by dsimp only [f]; omega)
  have hcard : Nat.linearDenumerant (fun _ : Fin (n + 1) ↦ 1) (m : ℤ) = B.card := by
    rw [Nat.linearDenumerant_def, ← Set.ncard_coe_finset B, Set.Finite.coe_toFinset]
  rw [hcard, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_le : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  rw [Nat.linearDenumerant_def, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun x _ ↦ Fin.init x)
    (fun x hx ↦ by
      rw [Nat.mem_linearDenumerantSet_iff]; simp only [Nat.cast_one, one_mul, Fin.init]
      exact_mod_cast (Finset.mem_filter.mp hx).2)
    (fun x y hx hy hxy ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, hmem_B] at hx hy
      have hxs := hx.1; have hys := hy.1; rw [Fin.sum_univ_castSucc] at hxs hys
      have hxi : ∑ i : Fin n, x i.castSucc = c := hx.2
      have hyi : ∑ i : Fin n, y i.castSucc = c := hy.2
      rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hxy, show x (Fin.last n) = y (Fin.last n)
        by omega])
    (fun y hy ↦ by
      have hys : ∑ i, y i = c := by
        have h := Nat.mem_linearDenumerantSet_iff.mp hy
        simp only [Nat.cast_one, one_mul] at h; exact_mod_cast h
      refine ⟨Fin.snoc (α := fun _ ↦ ℕ) y (m - c),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, by simp [f, hys]⟩), by simp [Fin.init_snoc]⟩
      rw [hmem_B, Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, hys]; omega)

/-- Inductive rising-factorial formula for `unitSumCount n (m : ℚ)` (`1 ≤ n`, `m : ℕ`), proved
directly via Gelfond's rising-product summation identity. -/
theorem unitSumCount_natCast_eq_risingProd {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (unitSumCount n (m : ℚ) : ℚ) =
      (((n - 1).factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range (n - 1), ((m : ℚ) + 1 + (j : ℚ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩; clear hn
  induction d generalizing m with
  | zero =>
    rw [zero_add, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, Finset.range_zero,
      Finset.prod_empty, mul_one, unitSumCount_natCast_eq_linearDenumerant]
    have hset : Nat.linearDenumerantSet (fun _ : Fin 1 ↦ 1) (m : ℤ) = {fun _ ↦ m} := by
      ext x; simp only [Nat.mem_linearDenumerantSet_iff, Fin.sum_univ_one, Nat.cast_one, one_mul,
        Set.mem_singleton_iff]
      exact ⟨fun hx ↦ funext fun i ↦ Fin.eq_zero i ▸ Int.ofNat.inj hx, fun h ↦ by rw [h]⟩
    rw [Nat.linearDenumerant_def, hset, Set.ncard_singleton, Nat.cast_one]
  | succ d ih =>
    rw [unitSumCount_succ (d + 1) m, Nat.cast_sum]
    simp only [Nat.add_sub_cancel] at ih ⊢; simp_rw [ih, ← Finset.mul_sum]
    have hshift :
        (∑ c ∈ Finset.range (m + 1), ∏ j ∈ Finset.range d, ((c : ℚ) + 1 + (j : ℚ))) =
          ∑ x ∈ Finset.Icc 1 (m + 1), ∏ j ∈ Finset.range d, ((x : ℚ) + (j : ℚ)) :=
      Finset.sum_bij (fun c _ ↦ c + 1)
        (fun c hc ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hc⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun x hx ↦ ⟨x - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hx; omega),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hx).1⟩)
        (fun _ _ ↦ by push_cast; rfl)
    rw [hshift]
    rcases d with _ | l
    · simp [Nat.card_Icc]
    · rw [sum_Icc_risingProd_eq (m + 1) l, ← mul_assoc,
        show (((l + 1).factorial : ℚ)⁻¹) * ((l : ℚ) + 2)⁻¹ = (((l + 2).factorial : ℚ)⁻¹) by
          rw [show (l : ℚ) + 2 = ((l + 2 : ℕ) : ℚ) by push_cast; rfl, ← mul_inv,
            ← Nat.cast_mul, mul_comm, ← Nat.factorial_succ (l + 1)]]
      exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)

/-- For `1 ≤ n` and any rational `m : ℚ`, `(unitSumCount n m : ℚ)` equals
`risingCoeff (m + 1) (n - 1)`. -/
theorem unitSumCount_eq_risingCoeff {n : ℕ} (hn : 1 ≤ n) (m : ℚ) :
    (unitSumCount n m : ℚ) = risingCoeff (m + 1) (n - 1) := by
  by_cases hpos : IsPosNatRat (m + 1)
  · obtain ⟨k, hk, hmk⟩ := hpos
    let c : ℕ := k - 1
    have hmc : m = (c : ℚ) := by
      rw [(Nat.sub_add_cancel hk).symm] at hmk; push_cast at hmk; linarith
    rw [hmc, unitSumCount_natCast_eq_risingProd hn c, risingCoeff_of_isPosNatRat
      (isPosNatRat_natCast_add_one c)]
  · rw [risingCoeff_of_not_isPosNatRat hpos, unitSumCount_of_not_nonneg_int n
      (fun ⟨c, hc⟩ ↦ hpos (hc ▸ isPosNatRat_natCast_add_one c)), Nat.cast_zero]

/-! ### Main linear Diophantine equation formula and threshold properties -/

/-- **Samsonadze's linear Diophantine equation formula** (arbitrary positive common multiple `M`):
for `1 ≤ n`, positive weights `a i`, and `∀ i, a i ∣ M`, `Nat.linearDenumerant a b` equals the
residue-box sum of `risingCoeff (blockQuotient M a b t + 1) (n - 1)`. -/
theorem linearDenumerant_eq_sum_risingCoeff_of_dvd {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {M : ℕ} (hM : 0 < M) (hdvd : ∀ i, a i ∣ M) (b : ℕ) :
    (Nat.linearDenumerant a (b : ℤ) : ℚ) =
      ∑ t ∈ Fintype.piFinset (fun i ↦ Finset.range (M / a i)),
        risingCoeff (blockQuotient M a b t + 1) (n - 1) := by
  rw [linearDenumerant_eq_sum_unitSumCount_of_dvd ha hM hdvd b, Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ ↦ unitSumCount_eq_risingCoeff hn (blockQuotient M a b t)

/-- **Samsonadze's linear Diophantine equation formula** at `M = Finset.univ.lcm a` (`1 ≤ n`). -/
theorem linearDenumerant_eq_sum_risingCoeff {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (b : ℕ) :
    (Nat.linearDenumerant a (b : ℤ) : ℚ) =
      ∑ t ∈ Fintype.piFinset (fun i ↦ Finset.range (Finset.univ.lcm a / a i)),
        risingCoeff (blockQuotient (Finset.univ.lcm a) a b t + 1) (n - 1) :=
  linearDenumerant_eq_sum_risingCoeff_of_dvd hn ha
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (ha i).ne'))
    (fun i ↦ Finset.dvd_lcm (Finset.mem_univ i)) b

/-- The residue-box summand count equals `∏ i, (M / a i)` independently of `b`. -/
theorem card_residueBox_eq_prod {n : ℕ} (M : ℕ) (a : Fin n → ℕ) :
    (Fintype.piFinset fun i : Fin n ↦ Finset.range (M / a i)).card = ∏ i, (M / a i) := by
  simp [Fintype.card_piFinset]

/-- When `0 < M` and `∀ i, a i ∣ M`, `∑ i, a i ≤ n * M` (guarding `n * M - ∑ i, a i` in `ℕ`). -/
theorem sum_le_mul_of_dvd {n M : ℕ} (hM : 0 < M) {a : Fin n → ℕ} (hdvd : ∀ i, a i ∣ M) :
    ∑ i, a i ≤ n * M := by
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ Nat.le_of_dvd hM (hdvd i)

/-- Whenever `n * M - ∑ i, a i ≤ b` and `∀ i, t i < M / a i`, `0 ≤ blockQuotient M a b t`. -/
theorem blockQuotient_nonneg_of_ge {n M : ℕ} {a : Fin n → ℕ} {b : ℕ}
    (hb : n * M - ∑ i, a i ≤ b) {t : Fin n → ℕ} (ht : ∀ i, t i < M / a i) :
    0 ≤ blockQuotient M a b t := by
  have hsum : (∑ i, a i * t i) + ∑ i, a i ≤ n * M := by
    rw [← Finset.sum_add_distrib]
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ M) fun i _ ↦
      calc a i * t i + a i = a i * (t i + 1) := by ring
        _ ≤ a i * (M / a i) := Nat.mul_le_mul_left (a i) (Nat.succ_le_of_lt (ht i))
        _ ≤ M := Nat.mul_div_le M (a i)
  have hcast : (∑ i, (a i : ℚ) * (t i : ℚ)) ≤ (b : ℚ) := by exact_mod_cast (by omega : _ ≤ b)
  rw [blockQuotient_def]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (by linarith)

/-- Specialization of `blockQuotient_nonneg_of_ge` to `M = Finset.univ.lcm a`. -/
theorem blockQuotient_lcm_nonneg_of_ge {n : ℕ} {a : Fin n → ℕ} {b : ℕ}
    (hb : n * Finset.univ.lcm a - ∑ i, a i ≤ b) {t : Fin n → ℕ}
    (ht : ∀ i, t i < Finset.univ.lcm a / a i) :
    0 ≤ blockQuotient (Finset.univ.lcm a) a b t :=
  blockQuotient_nonneg_of_ge hb ht

/-- Sharpness of `n * M - ∑ i, a i`: if `b < n * M - ∑ i, a i`, the top corner `t i = M / a i - 1`
satisfies `∀ i, t i < M / a i` and `blockQuotient M a b t < 0`. -/
theorem blockQuotient_neg_at_top_corner_of_lt {n M : ℕ} (hM : 0 < M) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hdvd : ∀ i, a i ∣ M) {b : ℕ} (hb : b < n * M - ∑ i, a i) :
    (∀ i, M / a i - 1 < M / a i) ∧ blockQuotient M a b (fun i ↦ M / a i - 1) < 0 := by
  have hd_pos (i : Fin n) : 0 < M / a i := Nat.div_pos (Nat.le_of_dvd hM (hdvd i)) (ha i)
  refine ⟨fun i ↦ Nat.sub_lt (hd_pos i) Nat.zero_lt_one, ?_⟩
  have hsum : (∑ i, a i * (M / a i - 1)) + ∑ i, a i = n * M := by
    rw [← Finset.sum_add_distrib]
    simpa using Finset.sum_congr (s₁ := Finset.univ) (g := fun _ ↦ M) rfl fun i _ ↦
      calc a i * (M / a i - 1) + a i = a i * (M / a i - 1 + 1) := by ring
        _ = M := by rw [Nat.sub_add_cancel (hd_pos i), Nat.mul_div_cancel' (hdvd i)]
  have hcast : (b : ℚ) < ∑ i, (a i : ℚ) * ((M / a i - 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : b < ∑ i, a i * (M / a i - 1))
  rw [blockQuotient_def]; exact mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr hM))
    (by linarith)

/-! ### Linear Diophantine inequality count and slack-variable formula -/

/-- Set of non-negative integer tuples `x : Fin n → ℕ` solving `∑ i, a i * x i ≤ b`. -/
def ineqDenumerantSet {n : ℕ} (a : Fin n → ℕ) (b : ℕ) : Set (Fin n → ℕ) :=
  {x | ∑ i, a i * x i ≤ b}

/-- Definitional expansion of `ineqDenumerantSet`. -/
theorem ineqDenumerantSet_def {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    ineqDenumerantSet a b = {x | ∑ i, a i * x i ≤ b} := rfl

/-- Membership characterization for `ineqDenumerantSet`. -/
@[simp, grind =]
theorem mem_ineqDenumerantSet_iff {n : ℕ} {a : Fin n → ℕ} {b : ℕ} {x : Fin n → ℕ} :
    x ∈ ineqDenumerantSet a b ↔ ∑ i, a i * x i ≤ b := Iff.rfl

/-- Number of non-negative integer solutions `x : Fin n → ℕ` to `∑ i, a i * x i ≤ b`. -/
noncomputable def ineqDenumerant {n : ℕ} (a : Fin n → ℕ) (b : ℕ) : ℕ :=
  (ineqDenumerantSet a b).ncard

/-- Definitional expansion of `ineqDenumerant`. -/
theorem ineqDenumerant_def {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    ineqDenumerant a b = (ineqDenumerantSet a b).ncard := rfl

private lemma ineqDenumerantSet_eq_coe_filter {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (b : ℕ) :
    ineqDenumerantSet a b =
      ↑((Fintype.piFinset fun i ↦ Finset.range (b / a i + 1)).filter
        fun x ↦ ∑ i, a i * x i ≤ b) := by
  ext x; simp only [mem_ineqDenumerantSet_iff, Finset.mem_coe, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun hx ↦ ⟨fun i ↦ Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (ha i)).mpr ?_), hx⟩,
    fun h ↦ h.2⟩
  linarith [(Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hx]

/-- When all weights `a i` are positive, `ineqDenumerantSet a b` is finite. -/
theorem finite_ineqDenumerantSet {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) (b : ℕ) :
    (ineqDenumerantSet a b).Finite := by
  rw [ineqDenumerantSet_eq_coe_filter ha b]; exact Finset.finite_toSet _

/-- Explicit finite filter formula for `ineqDenumerant a b` when all weights `a i` are positive. -/
theorem ineqDenumerant_eq_card_filter {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) (b : ℕ) :
    ineqDenumerant a b =
      ((Fintype.piFinset fun i ↦ Finset.range (b / a i + 1)).filter
        fun x ↦ ∑ i, a i * x i ≤ b).card := by
  rw [ineqDenumerant_def, ineqDenumerantSet_eq_coe_filter ha b, Set.ncard_coe_finset]

/-- At right-hand side `0` with positive weights `a i`, `ineqDenumerant a 0 = 1`. -/
@[simp]
theorem ineqDenumerant_zero_right {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    ineqDenumerant a 0 = 1 := by
  have hset : ineqDenumerantSet a 0 = {0} := by
    ext x; simp only [mem_ineqDenumerantSet_iff, Nat.le_zero, Finset.sum_eq_zero_iff,
      Finset.mem_univ, forall_const, Nat.mul_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ funext fun i ↦ (hx i).resolve_left (ha i).ne', fun h ↦ h ▸ fun _ ↦ Or.inr rfl⟩
  rw [ineqDenumerant_def, hset, Set.ncard_singleton]

private lemma snoc_one_mem_nat_sum {n : ℕ} {a : Fin n → ℕ} {b : ℕ}
    {y : Fin (n + 1) → ℕ} (hy : y ∈ Nat.linearDenumerantSet (Fin.snoc a 1) (b : ℤ)) :
    (∑ i : Fin n, a i * Fin.init y i) + y (Fin.last n) = b := by
  have hy' := Nat.mem_linearDenumerantSet_iff.mp hy; rw [Fin.sum_univ_castSucc] at hy'
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one, one_mul] at hy'
  exact_mod_cast hy'

/-- Bijection between non-negative solutions of `∑ i, a i * x i ≤ b` in `n` variables and
non-negative solutions of `x_{n+1} + ∑ i, a i * x i = b` in `n + 1` variables (`Fin.snoc a 1`). -/
def ineqSlackEquiv {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    ineqDenumerantSet a b ≃ Nat.linearDenumerantSet (Fin.snoc a 1) (b : ℤ) where
  toFun x := ⟨Fin.snoc x.1 (b - ∑ i, a i * x.1 i), by
    rw [Nat.mem_linearDenumerantSet_iff, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one, one_mul]
    exact_mod_cast Nat.add_sub_cancel' x.2⟩
  invFun y := ⟨Fin.init y.1, by rw [mem_ineqDenumerantSet_iff]; linarith [snoc_one_mem_nat_sum y.2]⟩
  left_inv := by intro x; ext i; simp [Fin.init_snoc]
  right_inv := by
    intro y; have hnat := snoc_one_mem_nat_sum y.2; refine Subtype.ext ?_
    change Fin.snoc (α := fun _ ↦ ℕ) (Fin.init y.1) (b - ∑ i, a i * Fin.init y.1 i) = y.1
    rw [show b - ∑ i, a i * Fin.init y.1 i = y.1 (Fin.last n) by omega, Fin.snoc_init_self]

/-- Forward evaluation of `ineqSlackEquiv` on underlying tuples. -/
@[simp]
theorem coe_ineqSlackEquiv_apply {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (x : ineqDenumerantSet a b) :
    (ineqSlackEquiv a b x : Fin (n + 1) → ℕ) = Fin.snoc x.1 (b - ∑ i, a i * x.1 i) := rfl

/-- Inverse evaluation of `ineqSlackEquiv` on underlying tuples. -/
@[simp]
theorem coe_ineqSlackEquiv_symm_apply {n : ℕ} (a : Fin n → ℕ) (b : ℕ)
    (y : Nat.linearDenumerantSet (Fin.snoc a 1) (b : ℤ)) :
    ((ineqSlackEquiv a b).symm y : Fin n → ℕ) = Fin.init y.1 := rfl

/-- Equality between `ineqDenumerant a b` and `Nat.linearDenumerant (Fin.snoc a 1) (b : ℤ)`. -/
theorem ineqDenumerant_eq_linearDenumerant_snoc_one {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    ineqDenumerant a b = Nat.linearDenumerant (Fin.snoc a 1) (b : ℤ) := by
  rw [ineqDenumerant_def, Nat.linearDenumerant_def, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (ineqSlackEquiv a b)

/-- Slack-extended residue-block quotient `(M : ℚ)⁻¹ * (b - (∑ i, a i * t i) - tLast)`. -/
def ineqBlockQuotient {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (b : ℕ) (t : Fin n → ℕ) (tLast : ℕ) : ℚ :=
  ((M : ℚ)⁻¹) * ((b : ℚ) - (∑ i, (a i : ℚ) * (t i : ℚ)) - (tLast : ℚ))

/-- Definitional expansion of `ineqBlockQuotient`. -/
theorem ineqBlockQuotient_def {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (b : ℕ) (t : Fin n → ℕ)
    (tLast : ℕ) :
    ineqBlockQuotient M a b t tLast =
      ((M : ℚ)⁻¹) * ((b : ℚ) - (∑ i, (a i : ℚ) * (t i : ℚ)) - (tLast : ℚ)) := rfl

/-- Compatibility of `ineqBlockQuotient` with `blockQuotient` on `Fin.snoc a 1` and `Fin.snoc t`. -/
theorem ineqBlockQuotient_eq_blockQuotient_snoc {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (b : ℕ)
    (t : Fin n → ℕ) (tLast : ℕ) :
    ineqBlockQuotient M a b t tLast = blockQuotient M (Fin.snoc a 1) b (Fin.snoc t tLast) := by
  rw [ineqBlockQuotient_def, blockQuotient_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one, one_mul]; ring

/-- **Samsonadze's linear Diophantine inequality formula** (arbitrary positive common multiple
`M`): for positive weights `a i` (`∀ i, a i ∣ M`) and `b : ℕ`, `(ineqDenumerant a b : ℚ)` equals
the double sum over `t i < M / a i` and `tLast < M` of
`risingCoeff (ineqBlockQuotient M a b t tLast + 1) n`. -/
theorem ineqDenumerant_eq_sum_risingCoeff_of_dvd {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {M : ℕ} (hM : 0 < M) (hdvd : ∀ i, a i ∣ M) (b : ℕ) :
    (ineqDenumerant a b : ℚ) =
      ∑ t ∈ Fintype.piFinset (fun i ↦ Finset.range (M / a i)),
        ∑ tLast ∈ Finset.range M, risingCoeff (ineqBlockQuotient M a b t tLast + 1) n := by
  let aExt : Fin (n + 1) → ℕ := Fin.snoc a 1
  have ha' : ∀ i, 0 < aExt i :=
    Fin.forall_fin_succ'.mpr ⟨fun i ↦ by simpa [aExt] using ha i, by simp [aExt]⟩
  have hdvd' : ∀ i, aExt i ∣ M :=
    Fin.forall_fin_succ'.mpr ⟨fun i ↦ by simpa [aExt] using hdvd i, by simp [aExt]⟩
  rw [ineqDenumerant_eq_linearDenumerant_snoc_one,
    linearDenumerant_eq_sum_risingCoeff_of_dvd (Nat.le_add_left 1 n) ha' hM hdvd' b,
    Nat.add_sub_cancel]
  symm; rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℕ)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h12 ↦ Prod.ext (by simpa [Fin.init_snoc] using congrArg Fin.init h12)
      (by simpa using congrFun h12 (Fin.last n)))
    (fun y hy ↦ ?_) (fun _ _ ↦ by rw [ineqBlockQuotient_eq_blockQuotient_snoc])
  · rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    exact Fintype.mem_piFinset.mpr <| Fin.forall_fin_succ'.mpr
      ⟨fun i ↦ by simpa [aExt] using hp.1 i, by simpa [aExt] using hp.2⟩
  · rw [Fintype.mem_piFinset] at hy
    refine ⟨(Fin.init y, y (Fin.last n)), Finset.mem_product.mpr ⟨?_, ?_⟩, Fin.snoc_init_self y⟩
    · exact Fintype.mem_piFinset.mpr fun i ↦ by simpa [aExt, Fin.init] using hy i.castSucc
    · simpa [aExt] using hy (Fin.last n)

/-- **Samsonadze's linear Diophantine inequality formula** at `M = Finset.univ.lcm a` (valid for
all `n : ℕ`). -/
theorem ineqDenumerant_eq_sum_risingCoeff {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) (b : ℕ) :
    (ineqDenumerant a b : ℚ) =
      ∑ t ∈ Fintype.piFinset (fun i ↦ Finset.range (Finset.univ.lcm a / a i)),
        ∑ tLast ∈ Finset.range (Finset.univ.lcm a),
          risingCoeff (ineqBlockQuotient (Finset.univ.lcm a) a b t tLast + 1) n :=
  ineqDenumerant_eq_sum_risingCoeff_of_dvd ha
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (ha i).ne'))
    (fun i ↦ Finset.dvd_lcm (Finset.mem_univ i)) b

/-! ### Concrete benchmark evaluations -/

/-- Concrete benchmark evaluations on `Fin 2`: `risingCoeff 3 2 = 6`, `risingCoeff 0 2 = 0`,
`risingCoeff (1 / 2) 2 = 0`, and `ineqDenumerant ![2, 3] 3 = 3`. -/
theorem equation_and_ineq_witness_fin_two :
    risingCoeff 3 2 = 6 ∧ risingCoeff 0 2 = 0 ∧ risingCoeff (1 / 2) 2 = 0 ∧
      ineqDenumerant ![2, 3] 3 = 3 := by
  have h1 : risingCoeff 3 2 = 6 := by
    have h := risingCoeff_natCast_add_one_eq_choose 2 2; norm_num at h ⊢; exact h
  have h3 : risingCoeff (1 / 2) 2 = 0 := risingCoeff_of_not_isPosNatRat
    (fun h ↦ by have hd := (isPosNatRat_iff_den_eq_one_and_num_pos (1 / 2)).mp h; norm_num at hd) 2
  have h4 : ineqDenumerant ![2, 3] 3 = 3 := by
    rw [ineqDenumerant_eq_card_filter (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩) 3]; decide
  exact ⟨h1, risingCoeff_of_le_zero le_rfl 2, h3, h4⟩

end Papers.arxiv_2310_17382
