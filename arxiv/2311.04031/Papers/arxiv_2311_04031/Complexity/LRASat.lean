module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Complexity.LIASat
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Init
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Existential Linear Real and Rational Arithmetic Satisfiability

This module formalizes **Proposition `prop:sat-reals`** (`main.tex:742-744`): satisfiability of
existential formulas in Linear Real Arithmetic (LRA) — and equivalently in Linear Rational
Arithmetic (`LRA_ℚ`) — is `NP`-complete.

The core technical result is `exists_small_lra_atoms`, which uses homogeneous positive scaling
together with `Matrix.exists_int_mulVec_le` to replace any real (or rational) solution of a finite
system of linear atoms by a small rational solution `p / d` (`d > 0`) whose numerator and
denominator bit-lengths are polynomial in the formula encoding size.

## Main definitions

* `Papers.arxiv_2311_04031.smallRatBound`: explicit integer bound for small rational solutions.
* `Papers.arxiv_2311_04031.ExistentialLRASat`: satisfiability language for `ExLinFormula` over
  `ℝ`.
* `Papers.arxiv_2311_04031.ExistentialLRAQSat`: satisfiability language for `ExLinFormula` over
  `ℚ`.
* `Papers.arxiv_2311_04031.checkLRASat`: polynomial-time scaled-integer verifier.

## Main results

* `Papers.arxiv_2311_04031.exists_small_lra_atoms`: small rational solution bound for any list
  of linear atoms over any linearly ordered field `K`.
* `Papers.arxiv_2311_04031.existentialLRASat_eq_LRAQSat`: existential satisfiability over `ℝ`
  and `ℚ` coincide.
* `Papers.arxiv_2311_04031.existentialLRASat_npComplete`: **Proposition `prop:sat-reals`**.
* `Papers.arxiv_2311_04031.existentialLRAQSat_npComplete`: `NP`-completeness over `ℚ`.
-/

public section

namespace Papers.arxiv_2311_04031

open Cslib.Complexity Turing.MultiTapeTM Matrix

/-- `LinAtom.evalScaledBool` with positive denominator `d` agrees with `LinAtom.eval` on the
rational vector `fun v => (w.getD v 0 : K) / (d : K)` over any linearly ordered field `K`. -/
theorem LinAtom.evalScaledBool_eq_true_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℤ} (hd : 0 < d) (w : List ℤ) (a : LinAtom) :
    a.evalScaledBool d w = true ↔ a.eval (fun v => (w.getD v 0 : K) / (d : K)) := by
  have hdK : (0 : K) < (d : K) := Int.cast_pos.mpr hd
  have hd0 : (d : K) ≠ 0 := ne_of_gt hdK
  cases a with
  | lt e =>
    simp only [LinAtom.evalScaledBool_lt, LinAtom.eval_lt,
      decide_eq_true_eq]
    have hmul := LinExpr.evalScaled_eq_mul_eval (K := K) (d := d) (w := w) (e := e) (ne_of_gt hd)
    constructor
    · intro h
      have hK : (e.evalScaled d w : K) < 0 := Int.cast_lt_zero.mpr h
      rw [hmul] at hK
      nlinarith
    · intro h
      have hK : (e.evalScaled d w : K) < 0 := by rw [hmul]; nlinarith
      exact Int.cast_lt_zero.mp hK
  | eq e =>
    simp only [LinAtom.evalScaledBool_eq,       LinAtom.eval_eq, decide_eq_true_eq]
    have hmul := LinExpr.evalScaled_eq_mul_eval (K := K) (d := d) (w := w) (e := e) (ne_of_gt hd)
    constructor
    · intro h
      have hK : (e.evalScaled d w : K) = 0 := by simp [h]
      rw [hmul] at hK
      exact (mul_eq_zero.mp hK).resolve_left hd0
    · intro h
      have hK : (e.evalScaled d w : K) = 0 := by rw [hmul, h, mul_zero]
      exact Int.cast_eq_zero.mp hK

/-- Explicit integer magnitude bound for small rational solutions of `K₀` linear atoms in `N`
variables whose encodings have length at most `L`. -/
@[expose] def smallRatBound (N K₀ L : ℕ) : ℕ :=
  let m := 2 * (N + 1) + (2 * K₀ + 1)
  Nat.factorial m * ((2 * K₀ + 1) * (2 ^ (2 * L) + 1) ^ 2 + 1) ^ m

private theorem factorial_le_pow_self (n : ℕ) : Nat.factorial n ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

/-- Polynomial binary bit-length bound for `smallRatBound`. -/
theorem size_smallRatBound_le (N K₀ L : ℕ) :
    (smallRatBound N K₀ L).size ≤
      let m := 2 * (N + 1) + (2 * K₀ + 1)
      m * m + (2 * K₀ + 4 * L + 4) * m + 1 := by
  set m := 2 * (N + 1) + (2 * K₀ + 1)
  rw [Nat.size_le]
  have hfac : Nat.factorial m ≤ 2 ^ (m * m) := by
    calc Nat.factorial m ≤ m ^ m := factorial_le_pow_self m
      _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le m
      _ = 2 ^ (m * m) := by rw [← Nat.pow_mul]
  have hbase : (2 * K₀ + 1) * (2 ^ (2 * L) + 1) ^ 2 + 1 ≤ 2 ^ (2 * K₀ + 4 * L + 4) := by
    have h1 : 2 * K₀ + 1 ≤ 2 ^ (2 * K₀ + 1) := Nat.lt_two_pow_self.le
    have h2 : 2 ^ (2 * L) + 1 ≤ 2 ^ (2 * L + 1) := by
      have : 1 ≤ 2 ^ (2 * L) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]; omega
    have h3 : (2 ^ (2 * L) + 1) ^ 2 ≤ 2 ^ (4 * L + 2) := by
      calc (2 ^ (2 * L) + 1) ^ 2 ≤ (2 ^ (2 * L + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 2 ^ (4 * L + 2) := by rw [← Nat.pow_mul]; congr 1; ring
    have h4 : (2 * K₀ + 1) * (2 ^ (2 * L) + 1) ^ 2 ≤ 2 ^ (2 * K₀ + 4 * L + 3) := by
      calc (2 * K₀ + 1) * (2 ^ (2 * L) + 1) ^ 2
          ≤ 2 ^ (2 * K₀ + 1) * 2 ^ (4 * L + 2) := Nat.mul_le_mul h1 h3
        _ = 2 ^ (2 * K₀ + 4 * L + 3) := by rw [← Nat.pow_add]; congr 1; omega
    have h5 : 1 ≤ 2 ^ (2 * K₀ + 4 * L + 3) := Nat.one_le_pow _ _ (by omega)
    have h6 : 2 ^ (2 * K₀ + 4 * L + 4) = 2 ^ (2 * K₀ + 4 * L + 3) * 2 := by
      rw [show 2 * K₀ + 4 * L + 4 = (2 * K₀ + 4 * L + 3) + 1 by omega, pow_succ]
    omega
  have hpow : ((2 * K₀ + 1) * (2 ^ (2 * L) + 1) ^ 2 + 1) ^ m ≤
      2 ^ ((2 * K₀ + 4 * L + 4) * m) := by
    calc _ ≤ (2 ^ (2 * K₀ + 4 * L + 4)) ^ m := Nat.pow_le_pow_left hbase m
      _ = 2 ^ ((2 * K₀ + 4 * L + 4) * m) := by rw [← Nat.pow_mul]
  have hprod : smallRatBound N K₀ L ≤ 2 ^ (m * m + (2 * K₀ + 4 * L + 4) * m) := by
    calc smallRatBound N K₀ L
        ≤ 2 ^ (m * m) * 2 ^ ((2 * K₀ + 4 * L + 4) * m) := Nat.mul_le_mul hfac hpow
      _ = 2 ^ (m * m + (2 * K₀ + 4 * L + 4) * m) := by rw [← Nat.pow_add]
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))

private theorem eval_extendFin_eq_sum {R : Type*} [CommRing R] {N : ℕ}
    (e : LinExpr) (x : Fin N → R) :
    e.eval (extendFin x) = (e.const : R) + ∑ j : Fin N, (e.coeff j.val : R) * x j := by
  simp only [LinExpr.eval_eq_const_add_sum]
  congr 1
  have hsplit := LinExpr.eval_eq_const_add_filter (extendFin x) e (fun p => decide (p.2 < N))
  have hzero : ((e.terms.filter fun p => !decide (p.2 < N)).map
      fun q => (q.1 : R) * extendFin x q.2).sum = 0 := by
    have h0 : ∀ l : List (ℤ × ℕ), (∀ p ∈ l, N ≤ p.2) →
        (l.map fun q => (q.1 : R) * extendFin x q.2).sum = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons,
          extendFin_of_ge x (hl p (by simp)), mul_zero, zero_add]
        exact ih fun q hq => hl q (by simp [hq])
    apply h0
    intro p hp
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp
    exact hp.2
  have hfilt_eq : LinExpr.eval (extendFin x) ⟨0, e.terms.filter fun p => decide (p.2 < N)⟩ =
      ∑ j : Fin N, (e.coeff j.val : R) * x j := by
    have hsub := LinExpr.eval_eq_const_add_sum_fin (extendFin x)
      ⟨0, e.terms.filter fun p => decide (p.2 < N)⟩
      (fun p hp => (decide_eq_true_eq.mp (List.mem_filter.mp hp).2))
    simp only [Int.cast_zero, zero_add, extendFin_of_lt _ (Fin.isLt _)] at hsub
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    simp only [LinExpr.coeff_eq_sum_filter]
    have hff : (e.terms.filter fun p => decide (p.2 < N)).filter (fun p => p.2 == j.val) =
        e.terms.filter (fun p => p.2 == j.val) := by
      rw [List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      by_cases hp : p.2 = j.val
      · simp [hp, j.isLt]
      · simp [hp]
    rw [hff]
  simp only [LinExpr.eval_eq_const_add_sum, Int.cast_zero, zero_add] at hsplit hfilt_eq
  rw [hzero, add_zero] at hsplit
  rw [← hfilt_eq]
  exact add_left_cancel hsplit

private theorem evalScaled_ofFn_eq_sum {N : ℕ} (e : LinExpr) (d : ℤ) (p : Fin N → ℤ) :
    e.evalScaled d (List.ofFn p) = e.const * d + ∑ j : Fin N, e.coeff j.val * p j := by
  have hfun : (fun v => (List.ofFn p).getD v 0) = extendFin p := by
    funext v
    by_cases hv : v < N
    · simp [hv]
    · simp [hv, extendFin_of_ge p (Nat.not_lt.mp hv)]
  have h1 := eval_extendFin_eq_sum (R := ℤ) ⟨0, e.terms⟩ p
  simp only [LinExpr.eval_eq_const_add_sum, Int.cast_id, zero_add,
    LinExpr.coeff_eq_sum_filter] at h1
  simp only [LinExpr.evalScaled_eq, LinExpr.coeff_eq_sum_filter]
  congr 1
  convert h1 using 1
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [congrFun hfun q.2]

/-- Small rational solution bound for a list of linear atoms over any linearly ordered field `K`:
any assignment `x₀ : Fin N → K` can be replaced by a small scaled integer pair `(d, p)` with
`0 < d`, `d ≤ smallRatBound N atoms.length L`, `|p j| ≤ smallRatBound N atoms.length L`, and
identical truth value on every atom in `atoms`. -/
theorem exists_small_lra_atoms {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N L : ℕ} (hL_pos : 1 ≤ L) (atoms : List LinAtom)
    (hlen_atom : ∀ a ∈ atoms, (encLinAtom a).length ≤ L) (x₀ : Fin N → K) :
    ∃ (d : ℤ) (p : Fin N → ℤ), 0 < d ∧
      (∀ a ∈ atoms, a.evalScaledBool d (List.ofFn p) = true ↔ a.eval (extendFin x₀)) ∧
      d ≤ (smallRatBound N atoms.length L : ℕ) ∧
      ∀ j, |p j| ≤ (smallRatBound N atoms.length L : ℕ) := by
  classical
  set K₀ := atoms.length
  -- Positive scaling factor `t ≥ 1` making all strict gaps at least `1`
  let atomExpr : Fin K₀ → LinExpr := fun k =>
    match atoms[k.val]'k.isLt with
    | .lt e => e
    | .eq e => e
  let invGap : Fin K₀ → K := fun k =>
    let v := (atomExpr k).eval (extendFin x₀)
    if v = 0 then 0 else |v|⁻¹
  have hinv_nonneg : ∀ k : Fin K₀, 0 ≤ invGap k := fun k => by
    dsimp only [invGap]
    split_ifs
    · exact le_refl 0
    · exact inv_nonneg.mpr (abs_nonneg _)
  let t : K := 1 + ∑ k : Fin K₀, invGap k
  have ht_ge_one : (1 : K) ≤ t := by
    have hsum : 0 ≤ ∑ k : Fin K₀, invGap k := Finset.sum_nonneg fun k _ => hinv_nonneg k
    linarith
  have ht_pos : (0 : K) < t := lt_of_lt_of_le zero_lt_one ht_ge_one
  have ht_gap : ∀ (k : Fin K₀), (atomExpr k).eval (extendFin x₀) ≠ 0 →
      (1 : K) ≤ t * |(atomExpr k).eval (extendFin x₀)| := by
    intro k hv
    have hle : |((atomExpr k).eval (extendFin x₀))|⁻¹ ≤ t := by
      have h1 : invGap k ≤ ∑ j : Fin K₀, invGap j :=
        Finset.single_le_sum (fun j _ => hinv_nonneg j) (Finset.mem_univ k)
      have h2 : invGap k = |(atomExpr k).eval (extendFin x₀)|⁻¹ := by
        simp [invGap, hv]
      linarith
    have habs_pos : 0 < |(atomExpr k).eval (extendFin x₀)| := abs_pos.mpr hv
    calc (1 : K) = |(atomExpr k).eval (extendFin x₀)|⁻¹ *
          |(atomExpr k).eval (extendFin x₀)| := (inv_mul_cancel₀ (ne_of_gt habs_pos)).symm
      _ ≤ t * |(atomExpr k).eval (extendFin x₀)| :=
        mul_le_mul_of_nonneg_right hle (le_of_lt habs_pos)
  -- Build homogeneous system `A *ᵥ (y, t) ≤ b` of size `(2 * K₀ + 1) × (N + 1)`
  let rowExpr : Fin (2 * K₀) → (ℤ × LinExpr) := fun i =>
    let a := atoms[i.val / 2]'(by omega)
    match a with
    | .lt e =>
      if e.eval (extendFin x₀) < 0 then (-1, e) else (0, e.neg)
    | .eq e =>
      if e.eval (extendFin x₀) = 0 then
        if i.val % 2 = 0 then (0, e) else (0, e.neg)
      else if e.eval (extendFin x₀) < 0 then (-1, e) else (-1, e.neg)
  let A : Matrix (Fin (2 * K₀ + 1)) (Fin (N + 1)) ℤ := fun i j =>
    if hi : i.val < 2 * K₀ then
      let e := (rowExpr ⟨i.val, hi⟩).2
      if hj : j.val < N then e.coeff j.val else e.const
    else
      if j.val < N then 0 else -1
  let b : Fin (2 * K₀ + 1) → ℤ := fun i =>
    if hi : i.val < 2 * K₀ then (rowExpr ⟨i.val, hi⟩).1 else -1
  let y₀ : Fin (N + 1) → K := Fin.snoc (fun j => t * x₀ j) t
  have hmul_row : ∀ (i : Fin (2 * K₀ + 1)) (hi : i.val < 2 * K₀),
      (A.map (Int.cast : ℤ → K) *ᵥ y₀) i =
        t * (rowExpr ⟨i.val, hi⟩).2.eval (extendFin x₀) := by
    intro i hi
    simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc]
    have hfirst : ∑ j : Fin N, (A i j.castSucc : K) * y₀ j.castSucc =
        t * ∑ j : Fin N, ((rowExpr ⟨i.val, hi⟩).2.coeff j.val : K) * x₀ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A, hi, ↓reduceDIte, Fin.val_castSucc, j.isLt, y₀, Fin.snoc_castSucc]
      ring
    have hlast : (A i (Fin.last N) : K) * y₀ (Fin.last N) =
        t * ((rowExpr ⟨i.val, hi⟩).2.const : K) := by
      simp only [A, hi, ↓reduceDIte, Fin.val_last, lt_irrefl, y₀, Fin.snoc_last]
      ring
    rw [hfirst, hlast, eval_extendFin_eq_sum]
    ring
  have hAy₀ : A.map (Int.cast : ℤ → K) *ᵥ y₀ ≤ fun i => (b i : K) := by
    intro i
    by_cases hi : i.val < 2 * K₀
    · rw [hmul_row i hi]
      simp only [b, hi, ↓reduceDIte, rowExpr]
      set k : Fin K₀ := ⟨i.val / 2, by omega⟩
      cases hget : atoms[i.val / 2]'(by omega) with
      | lt e =>
        have hae : atomExpr k = e := by simp [atomExpr, k, hget]
        dsimp only
        split_ifs with hlt
        · have hv : (atomExpr k).eval (extendFin x₀) ≠ 0 := by rw [hae]; exact ne_of_lt hlt
          have hg := ht_gap k hv
          rw [hae, abs_of_neg hlt] at hg
          push_cast; linarith
        · rw [LinExpr.eval_neg]; push_cast
          have hge : 0 ≤ e.eval (extendFin x₀) := not_lt.mp hlt
          nlinarith
      | eq e =>
        have hae : atomExpr k = e := by simp [atomExpr, k, hget]
        dsimp only
        split_ifs with heq hpar hlt
        · simp [heq]
        · simp [LinExpr.eval_neg, heq]
        · have hv : (atomExpr k).eval (extendFin x₀) ≠ 0 := by rw [hae]; exact heq
          have hg := ht_gap k hv
          rw [hae, abs_of_neg hlt] at hg
          push_cast; linarith
        · have hpos : 0 < e.eval (extendFin x₀) := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hv : (atomExpr k).eval (extendFin x₀) ≠ 0 := by rw [hae]; exact heq
          have hg := ht_gap k hv
          rw [hae, abs_of_pos hpos] at hg
          rw [LinExpr.eval_neg]; push_cast; linarith
    · simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.map_apply]
      simp only [A, b, hi, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last, lt_irrefl, Int.cast_neg,
        Int.cast_one, y₀, Fin.snoc_last]
      linarith
  have hcoeff_neg : ∀ (e : LinExpr) (v : ℕ), e.neg.coeff v = -e.coeff v := fun e v => by
    simp only [LinExpr.neg_terms, LinExpr.coeff_eq_sum_filter]
    induction e.terms with
    | nil => simp
    | cons p rest ih =>
      by_cases hp : (p.2 == v) = true
      · simp only [List.map_cons, List.filter_cons, hp, ↓reduceIte, List.sum_cons, ih]; ring
      · have hpf : (p.2 == v) = false := Bool.eq_false_iff.mpr hp
        simp only [List.map_cons, List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, ih]
  have hlen_expr : ∀ (e : LinExpr), (.lt e ∈ atoms ∨ .eq e ∈ atoms) →
      (encLinExpr e).length ≤ L := by
    intro e he
    rcases he with h | h
    · have h1 := hlen_atom (.lt e) h
      have h2 : (encLinExpr e).length ≤ (encLinAtom (.lt e)).length := by
        change _ ≤ (encSum encLinExpr encLinExpr (.inl e)).length; simp
      exact h2.trans h1
    · have h1 := hlen_atom (.eq e) h
      have h2 : (encLinExpr e).length ≤ (encLinAtom (.eq e)).length := by
        change _ ≤ (encSum encLinExpr encLinExpr (.inr e)).length; simp
      exact h2.trans h1
  have hB_aux : ∀ m : ℕ, m ≤ L → m * 2 ^ m ≤ 2 ^ (2 * L) := fun m hm => by
    have h1 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    calc m * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, two_mul]
      _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_le_B : (1 : ℤ) ≤ (2 ^ (2 * L) : ℕ) := by
    have : 1 ≤ 2 ^ (2 * L) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hA : ∀ i j, |A i j| ≤ (2 ^ (2 * L) : ℕ) := by
    intro i j
    simp only [A]
    split_ifs with hi hj
    · have ha_mem : atoms[i.val / 2]'(by omega) ∈ atoms := List.getElem_mem _
      have hcoeff_e : ∀ e : LinExpr, (encLinExpr e).length ≤ L →
          |e.coeff j.val| ≤ (2 ^ (2 * L) : ℕ) ∧ |e.neg.coeff j.val| ≤ (2 ^ (2 * L) : ℕ) := by
        intro e he
        have hc := abs_coeff_le_of_encLinExpr e j.val
        have hb := hB_aux _ he
        have h1 : |e.coeff j.val| ≤ (2 ^ (2 * L) : ℕ) := hc.trans (by exact_mod_cast hb)
        exact ⟨h1, by rw [hcoeff_neg, abs_neg]; exact h1⟩
      simp only [rowExpr]
      cases hget : atoms[i.val / 2]'(by omega) with
      | lt e =>
        have he := hlen_expr e (Or.inl (hget ▸ ha_mem))
        dsimp only
        split_ifs <;> [exact (hcoeff_e e he).1; exact (hcoeff_e e he).2]
      | eq e =>
        have he := hlen_expr e (Or.inr (hget ▸ ha_mem))
        dsimp only
        split_ifs <;> [exact (hcoeff_e e he).1; exact (hcoeff_e e he).2;
          exact (hcoeff_e e he).1; exact (hcoeff_e e he).2]
    · have ha_mem : atoms[i.val / 2]'(by omega) ∈ atoms := List.getElem_mem _
      have hconst_e : ∀ e : LinExpr, (encLinExpr e).length ≤ L →
          |e.const| ≤ (2 ^ (2 * L) : ℕ) ∧ |e.neg.const| ≤ (2 ^ (2 * L) : ℕ) := by
        intro e he
        have h1 := abs_const_le_two_pow_encLinExpr e
        have h2 : 2 ^ (encLinExpr e).length ≤ 2 ^ (2 * L) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : |e.const| ≤ (2 ^ (2 * L) : ℕ) := h1.trans (by exact_mod_cast h2)
        exact ⟨h3, by change |-e.const| ≤ _; rw [abs_neg]; exact h3⟩
      simp only [rowExpr]
      cases hget : atoms[i.val / 2]'(by omega) with
      | lt e =>
        have he := hlen_expr e (Or.inl (hget ▸ ha_mem))
        dsimp only
        split_ifs <;> [exact (hconst_e e he).1; exact (hconst_e e he).2]
      | eq e =>
        have he := hlen_expr e (Or.inr (hget ▸ ha_mem))
        dsimp only
        split_ifs <;> [exact (hconst_e e he).1; exact (hconst_e e he).2;
          exact (hconst_e e he).1; exact (hconst_e e he).2]
    · simp
    · simpa using h1_le_B
  have hb : ∀ i, |b i| ≤ (2 ^ (2 * L) : ℕ) := by
    intro i
    simp only [b]
    split_ifs with hi
    · simp only [rowExpr]
      cases atoms[i.val / 2]'(by omega) with
      | lt e => dsimp only; split_ifs <;> first | (simp; done) | simpa using h1_le_B
      | eq e => dsimp only; split_ifs <;> first | (simp; done) | simpa using h1_le_B
    · simpa using h1_le_B
  obtain ⟨D, q, hD_pos, hAq, _, hqB⟩ := exists_int_mulVec_le hA hb hAy₀
  let d : ℤ := q (Fin.last N)
  let p : Fin N → ℤ := fun j => q j.castSucc
  have hlast_row := hAq (Fin.last (2 * K₀))
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, A, b, Fin.val_last, lt_irrefl,
    ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, zero_mul, Finset.sum_const_zero,
    zero_add, Pi.smul_apply, smul_eq_mul] at hlast_row
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hmul_int : ∀ (i : Fin (2 * K₀ + 1)) (hi : i.val < 2 * K₀),
      (A *ᵥ q) i = (rowExpr ⟨i.val, hi⟩).2.evalScaled d (List.ofFn p) := by
    intro i hi
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, A, hi, ↓reduceDIte,
      Fin.val_castSucc, Fin.is_lt, Fin.val_last, lt_irrefl]
    rw [evalScaled_ofFn_eq_sum]
    dsimp only [d, p]
    ring
  have hB_eq :
      (Nat.factorial (2 * Fintype.card (Fin (N + 1)) + Fintype.card (Fin (2 * K₀ + 1))) *
        (Fintype.card (Fin (2 * K₀ + 1)) * (2 ^ (2 * L) + 1) ^ 2 + 1) ^
          (2 * Fintype.card (Fin (N + 1)) + Fintype.card (Fin (2 * K₀ + 1))) : ℕ) =
      (smallRatBound N K₀ L : ℕ) := by
    simp [smallRatBound, Fintype.card_fin]
  refine ⟨d, p, hd_pos, ?_, ?_, ?_⟩
  · intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨idx, hidx, rfl⟩ := ha
    have hi0 : (⟨2 * idx, by omega⟩ : Fin (2 * K₀ + 1)).val < 2 * K₀ := by
      change 2 * idx < 2 * K₀; omega
    have hi1 : (⟨2 * idx + 1, by omega⟩ : Fin (2 * K₀ + 1)).val < 2 * K₀ := by
      change 2 * idx + 1 < 2 * K₀; omega
    have hrow0 := hAq ⟨2 * idx, by omega⟩
    have hrow1 := hAq ⟨2 * idx + 1, by omega⟩
    rw [hmul_int _ hi0] at hrow0
    rw [hmul_int _ hi1] at hrow1
    simp only [Pi.smul_apply, smul_eq_mul, b, hi0, hi1, ↓reduceDIte, rowExpr] at hrow0 hrow1
    have hdiv0 : 2 * idx / 2 = idx := by omega
    have hdiv1 : (2 * idx + 1) / 2 = idx := by omega
    have hmod0 : 2 * idx % 2 = 0 := by omega
    have hmod1 : (2 * idx + 1) % 2 = 1 := by omega
    simp only [hdiv0, hdiv1, hmod0, hmod1] at hrow0 hrow1
    have hneg_scaled : ∀ e : LinExpr,
        e.neg.evalScaled d (List.ofFn p) = -e.evalScaled d (List.ofFn p) := fun e => by
      have h1 := evalScaled_ofFn_eq_sum e d p
      have h2 := evalScaled_ofFn_eq_sum e.neg d p
      have hc : e.neg.const = -e.const := rfl
      have hsum : ∑ j : Fin N, e.neg.coeff j.val * p j =
          -∑ j : Fin N, e.coeff j.val * p j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcoeff_neg]; ring
      rw [hc] at h2
      linarith
    cases hget : atoms[idx] with
    | lt e =>
      rw [hget] at hrow0
      dsimp only at hrow0
      simp only [LinAtom.evalScaledBool_lt, LinAtom.eval_lt,
        decide_eq_true_eq]
      by_cases hlt : e.eval (extendFin x₀) < 0
      · simp only [hlt, ↓reduceIte] at hrow0
        exact ⟨fun _ => hlt, fun _ => by linarith⟩
      · simp only [hlt, ↓reduceIte, hneg_scaled] at hrow0
        exact ⟨fun h => False.elim (by linarith), fun h => False.elim (hlt h)⟩
    | eq e =>
      rw [hget] at hrow0 hrow1
      dsimp only at hrow0 hrow1
      simp only [LinAtom.evalScaledBool_eq,         LinAtom.eval_eq, decide_eq_true_eq]
      by_cases heq0 : e.eval (extendFin x₀) = 0
      · simp only [heq0, ↓reduceIte, one_ne_zero, hneg_scaled] at hrow0 hrow1
        exact ⟨fun _ => heq0, fun _ => by linarith⟩
      · simp only [heq0, ↓reduceIte] at hrow0
        by_cases hlt : e.eval (extendFin x₀) < 0
        · simp only [hlt, ↓reduceIte] at hrow0
          exact ⟨fun h => False.elim (by linarith), fun h => False.elim (heq0 h)⟩
        · simp only [hlt, ↓reduceIte, hneg_scaled] at hrow0
          exact ⟨fun h => False.elim (by linarith), fun h => False.elim (heq0 h)⟩
  · have h := hqB (Fin.last N)
    rw [hB_eq] at h
    exact (le_abs_self d).trans h
  · intro j
    have h := hqB j.castSucc
    rw [hB_eq] at h
    exact h

/-! ### Existential LRA and Rational LRA Satisfiability (`prop:sat-reals`) -/

/-- Satisfiability language of existential Linear Real Arithmetic formulas over `ℝ`. -/
@[expose] def ExistentialLRASat : Set ExLinFormula :=
  {φ | φ.IsSat ℝ}

/-- Satisfiability language of existential Linear Rational Arithmetic formulas over `ℚ`. -/
@[expose] def ExistentialLRAQSat : Set ExLinFormula :=
  {φ | φ.IsSat ℚ}

/-- Polynomial-time verifier for `ExistentialLRASat` (and `ExistentialLRAQSat`): checks `0 < d`
and evaluates `φ.body` on the truncated scaled integer vector `(d, w.take (numFree + numBound))`. -/
@[expose] def checkLRASat (p : ExLinFormula × (ℤ × List ℤ)) : Bool :=
  let d := p.2.1
  let vals := p.2.2.take (p.1.numFree + p.1.numBound)
  decide (0 < d) && p.1.body.evalBool (LinAtom.evalScaledBool d vals)

/-- Soundness of `checkLRASat` over any linearly ordered field `K` (in particular `ℝ` and `ℚ`). -/
theorem isSat_of_checkLRASat {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {φ : ExLinFormula} {dw : ℤ × List ℤ} (h : checkLRASat (φ, dw) = true) :
    φ.IsSat K := by
  simp only [checkLRASat, Bool.and_eq_true, decide_eq_true_eq,
    BoolFormula.evalBool_eq_true_iff] at h
  obtain ⟨hd, hbody⟩ := h
  let d := dw.1
  let w := dw.2
  let z : Fin φ.numFree → K := fun i => (w.getD i.val 0 : K) / (d : K)
  let u : Fin φ.numBound → K := fun j => (w.getD (φ.numFree + j.val) 0 : K) / (d : K)
  have heq : ∀ v : ℕ, ((w.take (φ.numFree + φ.numBound)).getD v 0 : K) / (d : K) =
      extend2 z u v := by
    intro v
    by_cases h1 : v < φ.numFree
    · rw [extend2_left z u h1]
      simp only [z, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : v < φ.numFree + φ.numBound)]
    · by_cases h2 : v - φ.numFree < φ.numBound
      · have hv : φ.numFree + (v - φ.numFree) = v := by omega
        have hlt : v < φ.numFree + φ.numBound := by omega
        conv_rhs => rw [← hv]
        rw [extend2_right z u h2]
        simp only [u, hv, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
      · rw [extend2_ge z u (by omega)]
        have hlen : (w.take (φ.numFree + φ.numBound)).length ≤ v := by
          simp only [List.length_take]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none,
          Int.cast_zero, zero_div]
  refine ⟨z, u, ?_⟩
  refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mp hbody
  rw [LinAtom.evalScaledBool_eq_true_iff (K := K) hd]
  have hfun : (fun v => ((w.take (φ.numFree + φ.numBound)).getD v 0 : K) / (d : K)) =
      extend2 z u := funext heq
  rw [hfun]

private noncomputable def witnessPolyLRA : Polynomial ℕ :=
  let m : Polynomial ℕ := 6 * Polynomial.X + 3
  let e : Polynomial ℕ := m * m + (6 * Polynomial.X + 4) * m + 1
  2 * (e + 1) + 2 * Polynomial.X * (2 * (e + 1) + 1) + 2

private theorem exists_checkLRASat {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {φ : ExLinFormula} (hφ : φ.IsSat K) :
    ∃ dw : ℤ × List ℤ, checkLRASat (φ, dw) = true ∧
      (encPair encIntBin (encList encIntBin) dw).length ≤
        witnessPolyLRA.eval (encExLinFormula φ).length := by
  set L := (encExLinFormula φ).length
  set N := φ.numFree + φ.numBound
  set K₀ := φ.body.atoms.length
  obtain ⟨z₀, w₀, hsat⟩ := hφ
  let x₀ : Fin N → K := fun j => extend2 z₀ w₀ j.val
  have hext₀ : extendFin x₀ = extend2 z₀ w₀ := by
    funext i
    by_cases hi : i < N
    · simp [hi, x₀]
    · rw [extendFin_of_ge _ (by omega), extend2_ge _ _ (by omega)]
  have hL_pos : 1 ≤ L := by
    change 1 ≤ (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))
      (φ.numFree, φ.numBound, φ.body)).length
    simp only [length_encPair]; omega
  obtain ⟨d, p, hd, hagree, hdB, hpB⟩ := exists_small_lra_atoms hL_pos φ.body.atoms
    (fun a ha => (length_encAtom_le_of_mem_atoms encLinAtom ha).trans
      (length_body_le_encExLinFormula φ)) x₀
  refine ⟨(d, List.ofFn p), ?_, ?_⟩
  · simp only [checkLRASat, Bool.and_eq_true, decide_eq_true_eq,
      BoolFormula.evalBool_eq_true_iff]
    refine ⟨hd, ?_⟩
    have htake : (List.ofFn p).take N = List.ofFn p := List.take_of_length_le (by simp [N])
    rw [htake]
    exact (BoolFormula.eval_congr_atoms hagree).mpr (hext₀ ▸ hsat)
  · have hN : N ≤ 2 * L := by
      have h1 := numFree_le_length_encExLinFormula φ
      have h2 := numBound_le_length_encExLinFormula φ
      omega
    have hK₀ : K₀ ≤ L :=
      (length_atoms_le_encBoolFormula encLinAtom φ.body).trans (length_body_le_encExLinFormula φ)
    set M := 6 * L + 3
    set E := M * M + (6 * L + 4) * M + 1
    have hbits : (smallRatBound N K₀ L).size ≤ E := by
      refine (size_smallRatBound_le N K₀ L).trans ?_
      dsimp only [E, M]
      have hm : 2 * (N + 1) + (2 * K₀ + 1) ≤ 6 * L + 3 := by omega
      have hcoeff : 2 * K₀ + 4 * L + 4 ≤ 6 * L + 4 := by omega
      have hsq : (2 * (N + 1) + (2 * K₀ + 1)) * (2 * (N + 1) + (2 * K₀ + 1)) ≤
          (6 * L + 3) * (6 * L + 3) := Nat.mul_le_mul hm hm
      have hlin : (2 * K₀ + 4 * L + 4) * (2 * (N + 1) + (2 * K₀ + 1)) ≤
          (6 * L + 4) * (6 * L + 3) := Nat.mul_le_mul hcoeff hm
      omega
    have hlen_d : (encIntBin d).length ≤ E + 1 := by
      rw [length_encIntBin]
      have habs : d.natAbs ≤ smallRatBound N K₀ L := by
        have h : |d| ≤ (smallRatBound N K₀ L : ℕ) := by rwa [abs_of_pos hd]
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      exact Nat.add_le_add_right ((Nat.size_le_size habs).trans hbits) 1
    have hlen_p : ∀ z ∈ List.ofFn p, (encIntBin z).length ≤ E + 1 := fun z hz => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hz
      rw [length_encIntBin]
      have habs : (p j).natAbs ≤ smallRatBound N K₀ L := by
        have h := hpB j
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      exact Nat.add_le_add_right ((Nat.size_le_size habs).trans hbits) 1
    have hlen_list := length_encList_le encIntBin (List.ofFn p) hlen_p
    rw [List.length_ofFn] at hlen_list
    rw [length_encPair]
    have heval : witnessPolyLRA.eval L = 2 * (E + 1) + 2 * L * (2 * (E + 1) + 1) + 2 := by
      simp [witnessPolyLRA, E, M]
    rw [heval]
    have hmul : N * (2 * (E + 1) + 1) ≤ 2 * L * (2 * (E + 1) + 1) :=
      Nat.mul_le_mul_right _ hN
    dsimp only
    omega

/-- Existential satisfiability over `ℝ` and over `ℚ` define the exact same language. -/
theorem existentialLRASat_eq_LRAQSat : ExistentialLRASat = ExistentialLRAQSat := by
  ext φ
  constructor
  · intro h
    obtain ⟨dw, hchk, _⟩ := exists_checkLRASat (K := ℝ) h
    exact isSat_of_checkLRASat (K := ℚ) hchk
  · intro h
    obtain ⟨dw, hchk, _⟩ := exists_checkLRASat (K := ℚ) h
    exact isSat_of_checkLRASat (K := ℝ) hchk

private theorem computableInPolyTime_checkLRASat :
    ComputableInPolyTime checkLRASat
      (encPair encExLinFormula (encPair encIntBin (encList encIntBin))) encBool := by
  let encW := encPair encIntBin (encList encIntBin)
  let encIn := encPair encExLinFormula encW
  have htupleIn : ComputableInPolyTime
      (fun φ : ExLinFormula => (φ.numFree, φ.numBound, φ.body))
      encExLinFormula (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hphi := ComputableInPolyTime.fst encExLinFormula encW
  have hw := ComputableInPolyTime.snd encExLinFormula encW
  have hd : ComputableInPolyTime (fun p : ExLinFormula × (ℤ × List ℤ) => p.2.1) encIn encIntBin :=
    (ComputableInPolyTime.fst encIntBin (encList encIntBin)).comp' hw
  have hlist : ComputableInPolyTime (fun p : ExLinFormula × (ℤ × List ℤ) => p.2.2)
      encIn (encList encIntBin) :=
    (ComputableInPolyTime.snd encIntBin (encList encIntBin)).comp' hw
  have htup := htupleIn.comp' hphi
  have hnf := (ComputableInPolyTime.fst encUnary _).comp' htup
  have hnb := (ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' htup)
  have hbody := (ComputableInPolyTime.snd encUnary (encBoolFormula encLinAtom)).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' htup)
  have hN := ComputableInPolyTime.unary_add' hnf hnb
  have hvals := ComputableInPolyTime.listTakeWithInput hlist hN
  have hdw := ComputableInPolyTime.prod hd hvals
  have hAtom : ComputableInPolyTime
      (fun q : (ExLinFormula × (ℤ × List ℤ)) × LinAtom =>
        LinAtom.evalScaledBool q.1.2.1 (q.1.2.2.take (q.1.1.numFree + q.1.1.numBound)) q.2)
      (encPair encIn encLinAtom) encBool :=
    computableInPolyTime_linAtom_evalScaledBool.comp'
      (ComputableInPolyTime.prod (hdw.comp' (ComputableInPolyTime.fst encIn encLinAtom))
        (ComputableInPolyTime.snd encIn encLinAtom))
  have heval := computableInPolyTime_boolFormula_evalBool (encIn := encIn)
    (v := fun p a =>
      LinAtom.evalScaledBool p.2.1 (p.2.2.take (p.1.numFree + p.1.numBound)) a) hbody hAtom
  have hpos : ComputableInPolyTime (fun p : ExLinFormula × (ℤ × List ℤ) => decide (0 < p.2.1))
      encIn encBool := by
    have hneg := ComputableInPolyTime.intBin_isNeg.comp' hd
    have hzero := ComputableInPolyTime.intBin_isZero.comp' hd
    have hcond := ComputableInPolyTime.bool_and.comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.bool_not.comp' hneg)
        (ComputableInPolyTime.bool_not.comp' hzero))
    refine hcond.of_enc_eq fun p => ?_
    have hbool : (!decide (p.2.1 < 0) && !decide (p.2.1 = 0)) = decide (0 < p.2.1) := by
      by_cases h1 : p.2.1 < 0
      · simp [h1, show ¬(0 < p.2.1) by omega]
      · by_cases h2 : p.2.1 = 0
        · simp [h2]
        · simp [h1, h2, show 0 < p.2.1 by omega]
    rw [hbool]
  exact ComputableInPolyTime.bool_and.comp' (ComputableInPolyTime.prod hpos heval)

/-- Existential Linear Real Arithmetic satisfiability is in `NP`. -/
theorem existentialLRASat_mem_NP : ExistentialLRASat ∈ NP encExLinFormula :=
  mem_NP_of_check (.pair .intBin (.list .intBin)) computableInPolyTime_checkLRASat
    (fun _ _ h => isSat_of_checkLRASat (K := ℝ) h)
    (fun _ h => exists_checkLRASat (K := ℝ) h)

/-- **Proposition `prop:sat-reals`** (`main.tex:742-744`):
Satisfiability of existential formulas in Linear Real Arithmetic is `NP`-complete. -/
theorem existentialLRASat_npComplete : NPComplete encExLinFormula ExistentialLRASat :=
  ⟨existentialLRASat_mem_NP,
    CookLevin.SAT_npHard.trans (sat_polyTimeReducible_exLin (R := ℝ))⟩

/-- Satisfiability of existential formulas in Linear Rational Arithmetic (`LRA_ℚ`) is
`NP`-complete. -/
theorem existentialLRAQSat_npComplete : NPComplete encExLinFormula ExistentialLRAQSat := by
  rw [← existentialLRASat_eq_LRAQSat]
  exact existentialLRASat_npComplete

end Papers.arxiv_2311_04031
