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

public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational Definitions for Boolean Functions, Trace Monomials, and Nonlinearities

This module sets up the shared finite-field Boolean-function definitions used throughout the
formalization of Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu, and Qichun Wang, *"Trace Monomial
Boolean Functions with Large High-Order Nonlinearities"* (`arXiv:2309.11229v1`), built directly on
`TauCeti.reedMullerCode`, `BooleanFunction.zmod2Sign`, `hammingDist`, and finite-field traces.

## Main declarations

- `binaryWeight`, `bitSub`, `zmod_two_choose_eq_one_iff`: binary Hamming weight, bitwise inclusion,
  and Lucas's theorem modulo $2$.
- `absTrace`, `relTrace`: absolute and relative trace functions on finite fields of characteristic
  $2$, with additivity, Frobenius invariance, surjectivity, nondegeneracy, and fiber counts.
- `deriv`, `iterDeriv`: first-order and iterated Boolean derivatives $D_a f$ and
  $D_{a_1} \dots D_{a_k} f$.
- `rmCodeOver`: the $\mathbb{F}_2$-linear Reed–Muller subspace $\mathrm{RM}(r, n)$ on `F → ZMod 2`,
  defined via `TauCeti.reedMullerCode`.
- `hammingWeight`, `nonlinearityOrder`, `firstNonlinearity`, `walshTransform`, `maxAbsWalsh`:
  Hamming weight, $r$-th order nonlinearity $\mathrm{nl}_r(f)$, first-order nonlinearity
  $\mathrm{nl}(f)$, and Walsh transform $W_f(\alpha)$.
- `IsQuadraticFunction`, `polarMap`, `linearKernel`: quadratic Boolean functions, the polar map
  $B_q(x, y) = q(0) + q(x) + q(y) + q(x + y)$, and the linear kernel $\mathcal{E}_q$.

## Source correspondence

- `main.tex:451-535` (Section 2, `Preliminary` and `Definition \ref{kernel}`).
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

/-! ### 1. Finite-field trace in characteristic 2 and binary Hamming weight -/

section TraceAndBinaryWeight

/-- Binary Hamming weight (number of `1`-bits) of a natural number `d`. -/
def binaryWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + binaryWeight ((n + 1) / 2)

/-- Definitional recursion for `binaryWeight`. -/
lemma binaryWeight_zero : binaryWeight 0 = 0 := by rw [binaryWeight]

/-- Recursion step for `binaryWeight` on positive `n`. -/
lemma binaryWeight_eq_mod_add_div {n : ℕ} (hn : n ≠ 0) :
    binaryWeight n = n % 2 + binaryWeight (n / 2) := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ m => rw [binaryWeight]

/-- `binaryWeight (2 * n) = binaryWeight n`. -/
@[simp]
lemma binaryWeight_two_mul (n : ℕ) : binaryWeight (2 * n) = binaryWeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [binaryWeight_zero]
  · rw [binaryWeight_eq_mod_add_div (by omega), Nat.mul_mod_right, zero_add,
      Nat.mul_div_right n two_pos]

/-- `binaryWeight (2 * n + 1) = binaryWeight n + 1`. -/
@[simp]
lemma binaryWeight_two_mul_add_one (n : ℕ) : binaryWeight (2 * n + 1) = binaryWeight n + 1 := by
  rw [binaryWeight_eq_mod_add_div (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, add_comm]

lemma binaryWeight_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < binaryWeight n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [binaryWeight_eq_mod_add_div hn]
    by_cases hdiv : n / 2 = 0
    · omega
    · have := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) one_lt_two) hdiv
      omega

/-- `binaryWeight (2 ^ k) = 1`. -/
@[simp]
lemma binaryWeight_two_pow (k : ℕ) : binaryWeight (2 ^ k) = 1 := by
  induction k with
  | zero =>
    rw [pow_zero, show (1 : ℕ) = 2 * 0 + 1 by rfl, binaryWeight_two_mul_add_one,
      binaryWeight_zero]
  | succ k ih => rw [pow_succ', binaryWeight_two_mul, ih]

/-- `binaryWeight (2 ^ k - 1) = k`. -/
@[simp]
lemma binaryWeight_two_pow_sub_one (k : ℕ) : binaryWeight (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [binaryWeight_zero]
  | succ k ih =>
    have hpos : 0 < 2 ^ k := pow_pos two_pos k
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ']; omega
    rw [hpow, binaryWeight_two_mul_add_one, ih]

/-- Binary bitwise partial order `a ≼ b` (`∀ k, (a / 2 ^ k) % 2 ≤ (b / 2 ^ k) % 2`). -/
def bitSub (a b : ℕ) : Prop :=
  ∀ k : ℕ, (a / 2 ^ k) % 2 ≤ (b / 2 ^ k) % 2

/-- Definitional unfolding of `bitSub`. -/
lemma bitSub_def (a b : ℕ) :
    bitSub a b = ∀ k : ℕ, (a / 2 ^ k) % 2 ≤ (b / 2 ^ k) % 2 := by
  rw [bitSub]

/-- `bitSub a b` iff every bit of `a` is a bit of `b`. -/
lemma bitSub_iff (a b : ℕ) :
    bitSub a b ↔ ∀ k : ℕ, (a / 2 ^ k) % 2 ≤ (b / 2 ^ k) % 2 := by
  rw [bitSub]

/-- `bitSub a b` implies `a ≤ b`. -/
lemma le_of_bitSub {a b : ℕ} (h : bitSub a b) : a ≤ b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · exact Nat.zero_le b
    · have hhalf : bitSub (a / 2) (b / 2) := fun k ↦ by
        have hk := h (k + 1)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk
      have hdiv : a / 2 ≤ b / 2 := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) one_lt_two)
        hhalf
      have h0 := h 0
      simp only [pow_zero, Nat.div_one] at h0
      omega

/-- **Lucas's theorem mod 2**: `((b.choose a : ℕ) : ZMod 2) = 1 ↔ bitSub a b`. -/
theorem zmod_two_choose_eq_one_iff {a b : ℕ} :
    ((Nat.choose b a : ℕ) : ZMod 2) = 1 ↔ bitSub a b := by
  by_cases hab : a ≤ b
  · obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, b < 2 ^ m ∧ a < 2 ^ m :=
      ⟨b + 1, lt_of_lt_of_le (Nat.lt_pow_self one_lt_two) (Nat.pow_le_pow_right two_pos (by omega)),
        lt_of_le_of_lt hab (lt_of_lt_of_le (Nat.lt_pow_self one_lt_two)
          (Nat.pow_le_pow_right two_pos (by omega)))⟩
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hl := Choose.choose_modEq_prod_range_choose (n := b) (k := a) (p := 2) hm1 hm2
    have hz : ((Nat.choose b a : ℕ) : ZMod 2) =
        ∏ i ∈ Finset.range m, ((Nat.choose (b / 2 ^ i % 2) (a / 2 ^ i % 2) : ℕ) : ZMod 2) := by
      have hm := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr hl
      simpa only [Int.cast_natCast, Int.cast_prod, Nat.cast_prod] using hm
    rw [hz]
    have hterm : ∀ i : ℕ,
        ((Nat.choose (b / 2 ^ i % 2) (a / 2 ^ i % 2) : ℕ) : ZMod 2) =
          if a / 2 ^ i % 2 ≤ b / 2 ^ i % 2 then 1 else 0 := by
      intro i
      have ha2 : a / 2 ^ i % 2 < 2 := Nat.mod_lt _ two_pos
      have hb2 : b / 2 ^ i % 2 < 2 := Nat.mod_lt _ two_pos
      interval_cases ha : a / 2 ^ i % 2 <;> interval_cases hb : b / 2 ^ i % 2 <;> simp
    simp_rw [hterm]
    rw [Finset.prod_boole]
    have hsub_iff : bitSub a b ↔ ∀ i ∈ Finset.range m, a / 2 ^ i % 2 ≤ b / 2 ^ i % 2 := by
      constructor
      · intro h i _; exact h i
      · intro h i
        by_cases him : i < m
        · exact h i (Finset.mem_range.mpr him)
        · have hle : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
          rw [Nat.div_eq_of_lt (lt_of_lt_of_le hm2 hle), Nat.zero_mod]
          exact Nat.zero_le _
    rw [hsub_iff]
    split_ifs with hfilter
    · exact ⟨fun _ ↦ hfilter, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ absurd h hfilter⟩
  · constructor
    · intro h
      rw [Nat.choose_eq_zero_of_lt (not_le.mp hab), Nat.cast_zero] at h
      exact absurd h zero_ne_one
    · intro h
      exact absurd (le_of_bitSub h) hab

/-- `bitSub a b` implies `binaryWeight a ≤ binaryWeight b`, with equality iff `a = b`. -/
lemma binaryWeight_le_of_bitSub {a b : ℕ} (h : bitSub a b) :
    binaryWeight a ≤ binaryWeight b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · rw [binaryWeight_zero]; exact Nat.zero_le _
    · have hb : b ≠ 0 := by have := le_of_bitSub h; omega
      have hhalf : bitSub (a / 2) (b / 2) := fun k ↦ by
        have hk := h (k + 1)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk
      have hdiv := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) one_lt_two) hhalf
      have h0 := h 0
      simp only [pow_zero, Nat.div_one] at h0
      rw [binaryWeight_eq_mod_add_div ha, binaryWeight_eq_mod_add_div hb]
      omega

/-- If `bitSub a b` and `a ≠ b`, then `binaryWeight a < binaryWeight b`. -/
lemma binaryWeight_lt_of_bitSub_ne {a b : ℕ} (h : bitSub a b) (hne : a ≠ b) :
    binaryWeight a < binaryWeight b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · rw [binaryWeight_zero]
      exact binaryWeight_pos_of_ne_zero hne.symm
    · have hb : b ≠ 0 := by have := le_of_bitSub h; omega
      have hhalf : bitSub (a / 2) (b / 2) := fun k ↦ by
        have hk := h (k + 1)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk
      have h0 := h 0
      simp only [pow_zero, Nat.div_one] at h0
      rw [binaryWeight_eq_mod_add_div ha, binaryWeight_eq_mod_add_div hb]
      by_cases hmod : a % 2 = b % 2
      · have hne2 : a / 2 ≠ b / 2 := by omega
        have hlt := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) one_lt_two) hhalf hne2
        omega
      · have hle := binaryWeight_le_of_bitSub hhalf
        omega

/-- Absolute trace $\mathrm{tr}_n : F \to \mathbb{F}_2$ on a finite field extension of
$\mathbb{F}_2$. -/
noncomputable def absTrace (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) : ZMod 2 :=
  Algebra.trace (ZMod 2) F x

/-- Definitional unfolding of `absTrace`. -/
lemma absTrace_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    absTrace F x = Algebra.trace (ZMod 2) F x := by
  rw [absTrace]

/-- `absTrace F` is `ZMod 2`-linear. -/
noncomputable def absTraceLinearMap (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    F →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) F

@[simp]
lemma absTraceLinearMap_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) :
    absTraceLinearMap F x = absTrace F x := by
  rw [absTraceLinearMap, absTrace]

@[simp]
lemma absTrace_zero (F : Type*) [Field F] [Algebra (ZMod 2) F] : absTrace F 0 = 0 := by
  rw [absTrace_def, map_zero]

@[simp]
lemma absTrace_add {F : Type*} [Field F] [Algebra (ZMod 2) F] (x y : F) :
    absTrace F (x + y) = absTrace F x + absTrace F y := by
  simp only [absTrace_def, map_add]

@[simp]
lemma absTrace_neg {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) :
    absTrace F (-x) = absTrace F x := by
  have _ : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  rw [CharTwo.neg_eq]

@[simp]
lemma absTrace_sub {F : Type*} [Field F] [Algebra (ZMod 2) F] (x y : F) :
    absTrace F (x - y) = absTrace F x + absTrace F y := by
  have _ : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  rw [CharTwo.sub_eq_add, absTrace_add]

lemma absTrace_smul {F : Type*} [Field F] [Algebra (ZMod 2) F] (c : ZMod 2) (x : F) :
    absTrace F (c • x) = c * absTrace F x := by
  rw [absTrace_def, absTrace_def, (Algebra.trace (ZMod 2) F).map_smul c x, smul_eq_mul]

@[simp]
lemma absTrace_sum {ι : Type*} (s : Finset ι) {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (f : ι → F) : absTrace F (∑ i ∈ s, f i) = ∑ i ∈ s, absTrace F (f i) := by
  simp only [absTrace_def, map_sum]

/-- Relative trace $\mathrm{tr}_{L/K}$ for a subfield tower `ZMod 2 → K → L`. -/
noncomputable def relTrace (K L : Type*) [Field K] [Field L] [Algebra K L] (x : L) : K :=
  Algebra.trace K L x

lemma relTrace_def (K L : Type*) [Field K] [Field L] [Algebra K L] (x : L) :
    relTrace K L x = Algebra.trace K L x := by
  rw [relTrace]

@[simp]
lemma relTrace_add {K L : Type*} [Field K] [Field L] [Algebra K L] (x y : L) :
    relTrace K L (x + y) = relTrace K L x + relTrace K L y := by
  simp only [relTrace_def, map_add]

@[simp]
lemma relTrace_zero (K L : Type*) [Field K] [Field L] [Algebra K L] :
    relTrace K L 0 = 0 := by
  rw [relTrace_def, map_zero]

/-- Frobenius invariance `tr_{L/K}(x ^ (Nat.card K)) = tr_{L/K}(x)`. -/
theorem relTrace_pow_card {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L] (x : L) :
    relTrace K L (x ^ Nat.card K) = relTrace K L x := by
  have _ : Finite K := Finite.of_injective (algebraMap K L) (algebraMap K L).injective
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  apply (algebraMap K L).injective
  rw [relTrace_def, relTrace_def, FiniteField.algebraMap_trace_eq_sum_pow K L,
    FiniteField.algebraMap_trace_eq_sum_pow K L]
  set d := Module.finrank K L
  have hd : 1 ≤ d := Module.finrank_pos
  have hlhs : ∑ i ∈ Finset.range d, (x ^ Nat.card K) ^ Nat.card K ^ i =
      ∑ i ∈ Finset.range (d - 1 + 1), x ^ Nat.card K ^ (i + 1) := by
    rw [Nat.sub_add_cancel hd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, ← pow_succ']
  have hrhs : ∑ i ∈ Finset.range d, x ^ Nat.card K ^ i =
      ∑ i ∈ Finset.range (d - 1 + 1), x ^ Nat.card K ^ i := by
    rw [Nat.sub_add_cancel hd]
  rw [hlhs, hrhs, Finset.sum_range_succ, Finset.sum_range_succ']
  have hcard : Nat.card K ^ d = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Module.natCard_eq_pow_finrank (K := K) (V := L)]
  rw [Nat.sub_add_cancel hd, hcard, FiniteField.pow_card, pow_zero, pow_one, add_comm]

/-- Frobenius invariance `tr_n(x^2) = tr_n(x)` on a finite field of characteristic `2`. -/
@[simp]
theorem absTrace_sq {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (x : F) :
    absTrace F (x ^ 2) = absTrace F x := by
  simpa [absTrace_def, relTrace_def, Nat.card_zmod] using relTrace_pow_card (K := ZMod 2) (L := F) x

/-- Iterated Frobenius invariance `tr_n(x ^ (2 ^ k)) = tr_n(x)`. -/
@[simp]
theorem absTrace_pow_two_pow {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (k : ℕ) (x : F) : absTrace F (x ^ (2 ^ k)) = absTrace F x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, absTrace_sq, ih]

/-- Explicit Frobenius expansion of `absTrace F` in `F`. -/
theorem algebraMap_absTrace_eq_sum_pow {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) :
    algebraMap (ZMod 2) F (absTrace F x) =
      ∑ k ∈ Finset.range (Module.finrank (ZMod 2) F), x ^ (2 ^ k) := by
  rw [absTrace_def, FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F x, Nat.card_zmod]

/-- Surjectivity of `absTrace F : F → ZMod 2`. -/
theorem absTrace_surjective (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    Function.Surjective (absTrace F) := by
  intro c
  simpa [absTrace_def] using Algebra.trace_surjective (ZMod 2) F c

/-- Nondegeneracy of the trace pairing: if `tr_n(a * x) = 0` for all `x`, then `a = 0`. -/
theorem eq_zero_of_forall_absTrace_mul_eq_zero {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {a : F} (h : ∀ x : F, absTrace F (a * x) = 0) : a = 0 := by
  by_contra ha
  obtain ⟨y, hy⟩ := absTrace_surjective F (1 : ZMod 2)
  have h1 := h (a⁻¹ * y)
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, hy] at h1
  exact one_ne_zero h1

/-- Constant-trace characterization: if `x ↦ tr_n(a * x)` is constant, then `a = 0`. -/
theorem eq_zero_of_absTrace_mul_const {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {a : F} {c : ZMod 2} (h : ∀ x : F, absTrace F (a * x) = c) : a = 0 := by
  have hc0 : c = 0 := by simpa using (h 0).symm
  exact eq_zero_of_forall_absTrace_mul_eq_zero fun x ↦ (h x).trans hc0

/-- Number of elements in `F` with a given trace `c : ZMod 2` is `2 ^ (n - 1)`. -/
theorem card_filter_absTrace_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (c : ZMod 2) :
    #(Finset.univ.filter fun x : F ↦ absTrace F x = c) =
      2 ^ (Module.finrank (ZMod 2) F - 1) := by
  classical
  have hnc := FiniteField.natCard_trace_fiber (K := ZMod 2) (L := F) c
  rw [Nat.card_zmod, Module.finrank_eq_card_basis (Module.finBasis (ZMod 2) F)] at *
  have heq : #(Finset.univ.filter fun x : F ↦ absTrace F x = c) =
      Nat.card {x : F // Algebra.trace (ZMod 2) F x = c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [absTrace_def]
  rw [heq]
  exact hnc

/-- Transitivity of traces in a tower `ZMod 2 → K → L`. -/
theorem absTrace_eq_absTrace_relTrace {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) L] [Algebra K L] [IsScalarTower (ZMod 2) K L]
    (x : L) : absTrace L x = absTrace K (relTrace K L x) := by
  have _ : Finite K := Finite.of_injective (algebraMap K L) (algebraMap K L).injective
  simp only [absTrace_def, relTrace_def]
  exact (Algebra.trace_trace (R := ZMod 2) (S := K) (T := L) x).symm

end TraceAndBinaryWeight

/-! ### 2. Derivatives, Reed–Muller degree over `F`, nonlinearity, and Walsh transform -/

section BooleanDerivativesAndNonlinearity

/-- First-order derivative $D_a f(x) = f(x) + f(x + a)$ of a Boolean function `f : F → ZMod 2`. -/
def deriv {F : Type*} [Add F] (a : F) (f : F → ZMod 2) : F → ZMod 2 :=
  fun x ↦ f x + f (x + a)

lemma deriv_def {F : Type*} [Add F] (a : F) (f : F → ZMod 2) :
    deriv a f = fun x ↦ f x + f (x + a) := by
  ext x; rw [deriv]

@[simp]
lemma deriv_apply {F : Type*} [Add F] (a : F) (f : F → ZMod 2) (x : F) :
    deriv a f x = f x + f (x + a) := by
  rw [deriv]

@[simp]
lemma deriv_zero {F : Type*} [AddMonoid F] (f : F → ZMod 2) : deriv 0 f = 0 := by
  ext x
  simp only [deriv_apply, add_zero, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

@[simp]
lemma deriv_add {F : Type*} [Add F] (a : F) (f g : F → ZMod 2) :
    deriv a (f + g) = deriv a f + deriv a g := by
  ext x; simp only [deriv_apply, Pi.add_apply]; ring

@[simp]
lemma deriv_const {F : Type*} [Add F] (a : F) (c : ZMod 2) :
    deriv a (fun _ : F ↦ c) = 0 := by
  ext x
  simp only [deriv_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero c

lemma deriv_comm {F : Type*} [AddCommSemigroup F] (a b : F) (f : F → ZMod 2) :
    deriv a (deriv b f) = deriv b (deriv a f) := by
  ext x
  simp only [deriv_apply, add_assoc]
  rw [add_comm b a]
  ring

lemma deriv_comp_mul {F : Type*} [Ring F] (a c : F) (f : F → ZMod 2) (x : F) :
    deriv a (fun y ↦ f (c * y)) x = deriv (c * a) f (c * x) := by
  simp [deriv_apply, mul_add]

lemma add_self_eq_zero {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] (x : F) :
    x + x = 0 := by
  have h : (1 + 1 : ZMod 2) • x = 0 := by
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  simpa [add_smul, one_smul] using h

lemma deriv_add_self_apply {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    (a : F) (f : F → ZMod 2) (x : F) : deriv a f (x + a) = deriv a f x := by
  simp only [deriv_apply]
  rw [add_assoc, add_self_eq_zero, add_zero, add_comm]

@[simp]
lemma deriv_self {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] (a : F) (f : F → ZMod 2) :
    deriv a (deriv a f) = 0 := by
  ext x
  rw [deriv_apply, deriv_add_self_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- Iterated derivative $D_{a_1} \cdots D_{a_k} f$ along a list of directions `a : List F`. -/
def iterDeriv {F : Type*} [Add F] : List F → (F → ZMod 2) → (F → ZMod 2)
  | [], f => f
  | a :: as, f => deriv a (iterDeriv as f)

@[simp]
lemma iterDeriv_nil {F : Type*} [Add F] (f : F → ZMod 2) : iterDeriv [] f = f := by
  rw [iterDeriv]

@[simp]
lemma iterDeriv_cons {F : Type*} [Add F] (a : F) (as : List F) (f : F → ZMod 2) :
    iterDeriv (a :: as) f = deriv a (iterDeriv as f) := by
  rw [iterDeriv]

lemma iterDeriv_singleton {F : Type*} [Add F] (a : F) (f : F → ZMod 2) :
    iterDeriv [a] f = deriv a f := by
  rw [iterDeriv_cons, iterDeriv_nil]

lemma iterDeriv_append {F : Type*} [Add F] (as bs : List F) (f : F → ZMod 2) :
    iterDeriv (as ++ bs) f = iterDeriv as (iterDeriv bs f) := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih]

lemma iterDeriv_deriv_swap {F : Type*} [AddCommSemigroup F] (a : F) (as : List F)
    (f : F → ZMod 2) : iterDeriv as (deriv a f) = deriv a (iterDeriv as f) := by
  induction as with
  | nil => simp
  | cons b as ih => simp only [iterDeriv_cons, ih, deriv_comm]

lemma iterDeriv_perm {F : Type*} [AddCommSemigroup F] {as bs : List F} (h : as.Perm bs)
    (f : F → ZMod 2) : iterDeriv as f = iterDeriv bs f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [deriv_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp]
lemma iterDeriv_add {F : Type*} [Add F] (as : List F) (f g : F → ZMod 2) :
    iterDeriv as (f + g) = iterDeriv as f + iterDeriv as g := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Binary Reed–Muller code $\mathrm{RM}(r, n)$ transported to Boolean functions `F → ZMod 2` via a
basis of `F` over `ZMod 2`. -/
noncomputable def rmCodeOver (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℤ) : Submodule (ZMod 2) (F → ZMod 2) :=
  (TauCeti.reedMullerCode (ZMod 2) r (Module.finrank (ZMod 2) F)).comap
    ({ toFun := fun f v ↦ f ((Module.finBasis (ZMod 2) F).equivFun.symm v)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      (F → ZMod 2) →ₗ[ZMod 2] ((Fin (Module.finrank (ZMod 2) F) → ZMod 2) → ZMod 2))

/-- Definitional unfolding of `rmCodeOver`. -/
lemma rmCodeOver_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] (r : ℤ) :
    rmCodeOver F r =
      (TauCeti.reedMullerCode (ZMod 2) r (Module.finrank (ZMod 2) F)).comap
        ({ toFun := fun f v ↦ f ((Module.finBasis (ZMod 2) F).equivFun.symm v)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          (F → ZMod 2) →ₗ[ZMod 2] ((Fin (Module.finrank (ZMod 2) F) → ZMod 2) → ZMod 2)) := by
  rw [rmCodeOver]

lemma mem_rmCodeOver_iff {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {r : ℤ}
    {f : F → ZMod 2} :
    f ∈ rmCodeOver F r ↔
      (fun v ↦ f ((Module.finBasis (ZMod 2) F).equivFun.symm v)) ∈
        TauCeti.reedMullerCode (ZMod 2) r (Module.finrank (ZMod 2) F) := by
  rw [rmCodeOver_def]
  rfl

@[gcongr]
lemma rmCodeOver_mono (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] {r₁ r₂ : ℤ}
    (hr : r₁ ≤ r₂) : rmCodeOver F r₁ ≤ rmCodeOver F r₂ := by
  rw [rmCodeOver_def, rmCodeOver_def]
  exact Submodule.comap_mono (TauCeti.reedMullerCode_mono (ZMod 2) hr (Module.finrank (ZMod 2) F))

lemma rmCodeOver_of_neg (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] {r : ℤ}
    (hr : r < 0) : rmCodeOver F r = ⊥ := by
  ext f
  rw [mem_rmCodeOver_iff, TauCeti.reedMullerCode_of_neg (ZMod 2) hr, Submodule.mem_bot,
    Submodule.mem_bot]
  constructor
  · intro hf
    ext x
    have hx := congrFun hf ((Module.finBasis (ZMod 2) F).equivFun x)
    simpa using hx
  · rintro rfl
    rfl

@[simp]
lemma rmCodeOver_neg_one (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    rmCodeOver F (-1) = ⊥ :=
  rmCodeOver_of_neg F (by omega)

lemma rmCodeOver_eq_top_of_le (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] {r : ℤ}
    (hr : (Module.finrank (ZMod 2) F : ℤ) ≤ r) : rmCodeOver F r = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_rmCodeOver_iff, TauCeti.reedMullerCode_eq_top_of_le (ZMod 2) (by simpa using hr)]
  trivial

lemma const_mem_rmCodeOver (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] {r : ℤ}
    (hr : 0 ≤ r) (c : ZMod 2) : (fun _ : F ↦ c) ∈ rmCodeOver F r := by
  rw [mem_rmCodeOver_iff]
  have h1 : (fun _ : Fin (Module.finrank (ZMod 2) F) → ZMod 2 ↦ (1 : ZMod 2)) ∈
      TauCeti.reedMullerCode (ZMod 2) r (Module.finrank (ZMod 2) F) := by
    have h0 := TauCeti.monomialFun_mem_reedMullerCode (ZMod 2)
      (r := r) (n := Module.finrank (ZMod 2) F) (i := 0)
      (TauCeti.mem_reducedExponents_iff.mpr fun _ ↦ by rw [ZMod.card]; exact Nat.zero_lt_two)
      (by simpa using hr)
    rw [TauCeti.monomialFun_zero] at h0
    exact h0
  have hc : (fun _ : Fin (Module.finrank (ZMod 2) F) → ZMod 2 ↦ c) =
      c • (fun _ ↦ (1 : ZMod 2)) := by
    ext v; simp [Pi.smul_apply]
  rw [hc]
  exact (TauCeti.reedMullerCode (ZMod 2) r (Module.finrank (ZMod 2) F)).smul_mem c h1

/-- Hamming weight $\mathrm{wt}(f) = |\{x \in F \mid f(x) \neq 0\}|$ of a Boolean function. -/
def hammingWeight {F : Type*} [Fintype F] (f : F → ZMod 2) : ℕ :=
  hammingNorm f

lemma hammingWeight_def {F : Type*} [Fintype F] (f : F → ZMod 2) :
    hammingWeight f = hammingNorm f := by
  rw [hammingWeight]

lemma hammingWeight_apply {F : Type*} [Fintype F] (f : F → ZMod 2) :
    hammingWeight f = #{x : F | f x ≠ 0} := by
  rw [hammingWeight_def, hammingNorm]

lemma hammingWeight_eq_card_eq_one {F : Type*} [Fintype F] (f : F → ZMod 2) :
    hammingWeight f = #{x : F | f x = 1} := by
  rw [hammingWeight_apply]
  congr 1
  ext x
  have h : ∀ z : ZMod 2, z ≠ 0 ↔ z = 1 := by decide
  simp [h]

lemma hammingWeight_le_card {F : Type*} [Fintype F] (f : F → ZMod 2) :
    hammingWeight f ≤ Fintype.card F := by
  rw [hammingWeight_def]
  exact hammingNorm_le_card_fintype

lemma hammingWeight_add_const_one {F : Type*} [Fintype F] (f : F → ZMod 2) :
    hammingWeight (fun x ↦ f x + 1) = Fintype.card F - hammingWeight f := by
  classical
  rw [hammingWeight_apply, hammingWeight_apply]
  have h1 : ∀ z : ZMod 2, z + 1 ≠ 0 ↔ ¬ (z ≠ 0) := by decide
  have hfilt : (Finset.univ.filter fun x : F ↦ f x + 1 ≠ 0) =
      Finset.univ \ (Finset.univ.filter fun x : F ↦ f x ≠ 0) := by
    ext x; simp [h1]
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]

lemma hammingDist_eq_hammingWeight_add {F : Type*} [Fintype F] (f g : F → ZMod 2) :
    hammingDist f g = hammingWeight (f + g) := by
  rw [hammingDist_eq_hammingNorm, hammingWeight_def]
  have hneg : (-f : F → ZMod 2) = f := by
    ext x; exact CharTwo.neg_eq _
  rw [hneg]

/-- The $r$-th order nonlinearity $\mathrm{nl}_r(f) = \min_{\deg(g) \le r} \mathrm{d}(f, g)$. -/
noncomputable def nonlinearityOrder (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℤ) (f : F → ZMod 2) : ℕ :=
  sInf {d : ℕ | ∃ g ∈ rmCodeOver F r, hammingDist f g = d}

/-- First-order nonlinearity $\mathrm{nl}(f) = \mathrm{nl}_1(f)$. -/
noncomputable abbrev firstNonlinearity (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → ZMod 2) : ℕ :=
  nonlinearityOrder F 1 f

lemma nonlinearityOrder_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℤ) (f : F → ZMod 2) :
    nonlinearityOrder F r f = sInf {d : ℕ | ∃ g ∈ rmCodeOver F r, hammingDist f g = d} := by
  rw [nonlinearityOrder]

lemma nonlinearityOrder_le_hammingDist {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℤ} {f g : F → ZMod 2} (hg : g ∈ rmCodeOver F r) :
    nonlinearityOrder F r f ≤ hammingDist f g := by
  rw [nonlinearityOrder_def]
  exact Nat.sInf_le ⟨g, hg, rfl⟩

lemma le_nonlinearityOrder {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℤ} {f : F → ZMod 2} {m : ℕ}
    (hm : ∀ g ∈ rmCodeOver F r, m ≤ hammingDist f g) : m ≤ nonlinearityOrder F r f := by
  rw [nonlinearityOrder_def]
  exact le_csInf ⟨hammingDist f 0, ⟨0, Submodule.zero_mem _, rfl⟩⟩ fun _ ⟨g, hg, heq⟩ ↦
    heq ▸ hm g hg

lemma exists_rmCodeOver_hammingDist_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℤ) (f : F → ZMod 2) :
    ∃ g ∈ rmCodeOver F r, hammingDist f g = nonlinearityOrder F r f := by
  have hne : {d : ℕ | ∃ g ∈ rmCodeOver F r, hammingDist f g = d}.Nonempty :=
    ⟨hammingDist f 0, 0, Submodule.zero_mem _, rfl⟩
  rw [nonlinearityOrder_def]
  exact Nat.sInf_mem hne

lemma nonlinearityOrder_mono_left {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂) (f : F → ZMod 2) :
    nonlinearityOrder F r₂ f ≤ nonlinearityOrder F r₁ f := by
  obtain ⟨g, hg, hdist⟩ := exists_rmCodeOver_hammingDist_eq r₁ f
  exact hdist ▸ nonlinearityOrder_le_hammingDist (rmCodeOver_mono F hr hg)

lemma nonlinearityOrder_add_rmCodeOver {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℤ} (f : F → ZMod 2) {h : F → ZMod 2} (hh : h ∈ rmCodeOver F r) :
    nonlinearityOrder F r (f + h) = nonlinearityOrder F r f := by
  have heq : ∀ φ : F → ZMod 2,
      {d : ℕ | ∃ g ∈ rmCodeOver F r, hammingDist (φ + h) g = d} =
        {d : ℕ | ∃ g ∈ rmCodeOver F r, hammingDist φ g = d} := by
    intro φ
    ext d
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g + h, Submodule.add_mem _ hg hh, ?_⟩
      rw [hammingDist_eq_hammingWeight_add, hammingDist_eq_hammingWeight_add]
      have h2 : φ + h + g = φ + (g + h) := by
        ext x; simp only [Pi.add_apply]; ring
      rw [h2]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g + h, Submodule.add_mem _ hg hh, ?_⟩
      rw [hammingDist_eq_hammingWeight_add, hammingDist_eq_hammingWeight_add]
      have h2 : φ + h + (g + h) = φ + g := by
        ext x; simp only [Pi.add_apply]
        have hz : h x + h x = 0 := CharTwo.add_self_eq_zero _
        rw [add_assoc, add_comm (h x), add_assoc, hz, add_zero]
      rw [h2]
  simp only [nonlinearityOrder_def, heq]

lemma nonlinearityOrder_le_half_card {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℤ} (hr : 0 ≤ r) (f : F → ZMod 2) :
    2 * nonlinearityOrder F r f ≤ Fintype.card F := by
  have h0 : nonlinearityOrder F r f ≤ hammingWeight f := by
    simpa [hammingDist_eq_hammingWeight_add] using
      nonlinearityOrder_le_hammingDist (f := f)
        (Submodule.zero_mem (rmCodeOver F r) : (0 : F → ZMod 2) ∈ _)
  have h1 : nonlinearityOrder F r f ≤ Fintype.card F - hammingWeight f := by
    have hc := nonlinearityOrder_le_hammingDist (f := f) (const_mem_rmCodeOver F hr (1 : ZMod 2))
    rw [hammingDist_eq_hammingWeight_add,
      show hammingWeight (f + fun _ ↦ (1 : ZMod 2)) = hammingWeight fun x ↦ f x + 1 from rfl,
      hammingWeight_add_const_one f] at hc
    exact hc
  have hle := hammingWeight_le_card f
  omega

/-- Walsh transform $W_f(\alpha) = \sum_{x \in F} (-1)^{f(x) + \mathrm{tr}_n(\alpha x)}$. -/
noncomputable def walshTransform (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → ZMod 2) (α : F) : ℝ :=
  ∑ x : F, BooleanFunction.zmod2Sign (f x + absTrace F (α * x))

lemma walshTransform_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → ZMod 2) (α : F) :
    walshTransform F f α =
      ∑ x : F, BooleanFunction.zmod2Sign (f x + absTrace F (α * x)) := by
  rw [walshTransform]

lemma walshTransform_apply (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → ZMod 2) (α : F) :
    walshTransform F f α =
      ∑ x : F, BooleanFunction.zmod2Sign (f x + absTrace F (α * x)) := by
  rw [walshTransform]

lemma abs_walshTransform_le_card (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → ZMod 2) (α : F) :
    |walshTransform F f α| ≤ Fintype.card F := by
  rw [walshTransform_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [BooleanFunction.abs_zmod2Sign]

/-- Maximum absolute value $\max_{\alpha \in F} |W_f(\alpha)|$ of the Walsh transform. -/
noncomputable def maxAbsWalsh (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → ZMod 2) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun α : F ↦ |walshTransform F f α|

lemma maxAbsWalsh_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] (f : F → ZMod 2) :
    maxAbsWalsh F f = Finset.univ.sup' Finset.univ_nonempty fun α : F ↦ |walshTransform F f α| := by
  rw [maxAbsWalsh]

lemma abs_walshTransform_le_maxAbsWalsh (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → ZMod 2) (α : F) : |walshTransform F f α| ≤ maxAbsWalsh F f := by
  rw [maxAbsWalsh_def]
  exact Finset.le_sup' (fun β : F ↦ |walshTransform F f β|) (Finset.mem_univ α)

lemma exists_abs_walshTransform_eq_maxAbsWalsh (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (f : F → ZMod 2) :
    ∃ α : F, |walshTransform F f α| = maxAbsWalsh F f := by
  rw [maxAbsWalsh_def]
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun β : F ↦ |walshTransform F f β|
  exact ⟨α, hα.symm⟩

/-- A Boolean function $q : F \to \mathbb{F}_2$ is quadratic if $\deg(q) \le 2$. -/
def IsQuadraticFunction (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (q : F → ZMod 2) : Prop :=
  q ∈ rmCodeOver F 2

lemma isQuadraticFunction_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (q : F → ZMod 2) : IsQuadraticFunction F q = (q ∈ rmCodeOver F 2) := by
  rw [IsQuadraticFunction]

lemma isQuadraticFunction_iff (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} : IsQuadraticFunction F q ↔ q ∈ rmCodeOver F 2 := by
  rw [IsQuadraticFunction]

/-- The associated polar map $B_q(x, y) = q(0) + q(x) + q(y) + q(x + y)$. -/
def polarMap {F : Type*} [Zero F] [Add F] (q : F → ZMod 2) (x y : F) : ZMod 2 :=
  q 0 + q x + q y + q (x + y)

lemma polarMap_def {F : Type*} [Zero F] [Add F] (q : F → ZMod 2) (x y : F) :
    polarMap q x y = q 0 + q x + q y + q (x + y) := by
  rw [polarMap]

@[simp]
lemma polarMap_apply {F : Type*} [Zero F] [Add F] (q : F → ZMod 2) (x y : F) :
    polarMap q x y = q 0 + q x + q y + q (x + y) := by
  rw [polarMap]

lemma polarMap_zero_left {F : Type*} [AddZeroClass F] (q : F → ZMod 2) (y : F) :
    polarMap q 0 y = 0 := by
  simp only [polarMap_apply, zero_add]
  have hz : ∀ a b : ZMod 2, a + a + b + b = 0 := by decide
  exact hz _ _

lemma polarMap_zero_right {F : Type*} [AddZeroClass F] (q : F → ZMod 2) (x : F) :
    polarMap q x 0 = 0 := by
  simp only [polarMap_apply, add_zero]
  have hz : ∀ a b : ZMod 2, a + b + a + b = 0 := by decide
  exact hz _ _

lemma polarMap_self {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] (q : F → ZMod 2) (x : F) :
    polarMap q x x = 0 := by
  simp only [polarMap_apply, add_self_eq_zero]
  have hz : ∀ a b : ZMod 2, a + b + b + a = 0 := by decide
  exact hz _ _

lemma polarMap_comm {F : Type*} [Zero F] [AddCommMagma F] (q : F → ZMod 2) (x y : F) :
    polarMap q x y = polarMap q y x := by
  simp only [polarMap_apply, add_comm y x]
  ring

lemma polarMap_eq_deriv_add_deriv_zero {F : Type*} [AddZeroClass F] (q : F → ZMod 2) (x y : F) :
    polarMap q x y = deriv y q x + deriv y q 0 := by
  simp only [polarMap_apply, deriv_apply, zero_add]
  ring

/-- The linear kernel $\mathcal{E}_q = \mathcal{E}_0 \cup \mathcal{E}_1$ of a Boolean function
`q`. -/
def linearKernel (F : Type*) [Add F] (q : F → ZMod 2) : Set F :=
  {b : F | ∀ x : F, deriv b q x = 0} ∪ {b : F | ∀ x : F, deriv b q x = 1}

lemma linearKernel_def (F : Type*) [Add F] (q : F → ZMod 2) :
    linearKernel F q =
      {b : F | ∀ x : F, deriv b q x = 0} ∪ {b : F | ∀ x : F, deriv b q x = 1} := by
  rw [linearKernel]

lemma mem_linearKernel_iff {F : Type*} [Add F] {q : F → ZMod 2} {b : F} :
    b ∈ linearKernel F q ↔ (∀ x : F, deriv b q x = 0) ∨ (∀ x : F, deriv b q x = 1) := by
  rw [linearKernel]
  rfl

lemma mem_linearKernel_iff_deriv_eq_const {F : Type*} [AddZeroClass F] {q : F → ZMod 2} {b : F} :
    b ∈ linearKernel F q ↔ ∀ x : F, deriv b q x = deriv b q 0 := by
  rw [mem_linearKernel_iff]
  constructor
  · rintro (h | h) x
    · rw [h x, h 0]
    · rw [h x, h 0]
  · intro h
    have hz : deriv b q 0 = 0 ∨ deriv b q 0 = 1 := by
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact this _
    rcases hz with h0 | h1
    · exact Or.inl fun x ↦ (h x).trans h0
    · exact Or.inr fun x ↦ (h x).trans h1

lemma mem_linearKernel_iff_polarMap_eq_zero {F : Type*} [AddZeroClass F] {q : F → ZMod 2} {b : F} :
    b ∈ linearKernel F q ↔ ∀ x : F, polarMap q x b = 0 := by
  rw [mem_linearKernel_iff_deriv_eq_const]
  refine forall_congr' fun x ↦ ?_
  rw [polarMap_eq_deriv_add_deriv_zero]
  have hz : ∀ u v : ZMod 2, u = v ↔ u + v = 0 := by decide
  exact hz _ _

end BooleanDerivativesAndNonlinearity

end Papers.arxiv_2309_11229
