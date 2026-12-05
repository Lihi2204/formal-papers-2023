module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiraku Kawanoue, "On a conjecture of
   Feigin, Wang and Yoshinaga", arXiv:2311.09045, https://arxiv.org/abs/2311.09045. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09045.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-Integer Descending Pochhammers, Lemma 2, and Lemma 3

This module formalizes Section (3) (Lemma 2, the auxiliary sums `termG`, `partialU`, `termN`,
and Lemma 3) of Kawanoue's note `arXiv:2311.09045`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_09045.descPochZ`: integer-indexed descending Pochhammer `(a)_n` in a
  field `K`.
* `Papers.arxiv_2311_09045.lem2_finset`, `Papers.arxiv_2311_09045.lem2_tsum`,
  `Papers.arxiv_2311_09045.lem2_ratFunc`: Lemma 2 summing `(b + t)_{2t} / (z + t)_{2t+2}`
  for `t ≥ a`.
* `Papers.arxiv_2311_09045.termG`, `Papers.arxiv_2311_09045.partialU`,
  `Papers.arxiv_2311_09045.termN`: the recurrence sequences $G_{i,m,k,t}$, $U_{i,m,k,l}$,
  and $N_{i,m,k,l}$.
* `Papers.arxiv_2311_09045.termN_eq`, `Papers.arxiv_2311_09045.termN_zero_eq_zero`,
  `Papers.arxiv_2311_09045.termN_zero_eq_zero_ratFunc`: Lemma 3 and its $l = 0$ vanishing.

## Source correspondence

* `main.tex` (`arXiv:2311.09045`):
  - Lines 341–363: `lem2_finset`, `lem2_tsum`, `lem2_ratFunc_add_C`,
    `lem2_ratFunc`.
  - Lines 365–561: `descPochZ`, `termG`, `partialU`, `termN`, `termN_eq`,
    `termN_zero_eq_zero`, `termN_zero_eq_zero_ratFunc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09045

noncomputable section

open scoped RatFunc

/-! ### Integer-indexed descending Pochhammer and nonvanishing helpers -/

section DescPochZ

/-- Integer-indexed descending Pochhammer `(a)_n` in a field `K`: for `n ≥ 0`, this is
`descPoch a n.toNat`; for `n < 0`, it is `(descPoch (a + (-n).toNat) (-n).toNat)⁻¹`. -/
def descPochZ {K : Type*} [Field K] (a : K) (n : ℤ) : K :=
  if 0 ≤ n then descPoch a n.toNat else (descPoch (a + ((-n).toNat : K)) (-n).toNat)⁻¹

lemma descPochZ_def {K : Type*} [Field K] (a : K) (n : ℤ) :
    descPochZ a n =
      if 0 ≤ n then descPoch a n.toNat else (descPoch (a + ((-n).toNat : K)) (-n).toNat)⁻¹ := by
  rfl

@[simp]
theorem descPochZ_natCast {K : Type*} [Field K] (a : K) (n : ℕ) :
    descPochZ a (n : ℤ) = descPoch a n := by
  simp [descPochZ_def]

@[simp]
theorem descPochZ_zero {K : Type*} [Field K] (a : K) : descPochZ a 0 = 1 := by
  simp [descPochZ_def]

@[simp]
theorem descPochZ_one {K : Type*} [Field K] (a : K) : descPochZ a 1 = a := by
  simp [descPochZ_def]

theorem descPochZ_neg_natCast {K : Type*} [Field K] (a : K) (n : ℕ) :
    descPochZ a (-(n : ℤ)) = (descPoch (a + n) n)⁻¹ := by
  cases n with
  | zero => simp [descPochZ_def]
  | succ n =>
    rw [descPochZ_def]
    have hneg : ¬ (0 : ℤ) ≤ -(n + 1 : ℕ) := by omega
    have hto : (-(-(n + 1 : ℕ) : ℤ)).toNat = n + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h => (hneg h).elim), hto]

@[simp]
theorem descPochZ_neg_one {K : Type*} [Field K] (a : K) : descPochZ a (-1) = (a + 1)⁻¹ := by
  simpa using descPochZ_neg_natCast a 1

theorem descPochZ_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : K) (n : ℤ) :
    f (descPochZ a n) = descPochZ (f a) n := by
  rw [descPochZ_def, descPochZ_def]
  split_ifs
  · exact descPoch_map f a n.toNat
  · simp [descPoch_map]

private theorem descPoch_add_int_ne_zero {K : Type*} [Field K] {a : K}
    (ha : ∀ k : ℤ, a + k ≠ 0) (c : ℤ) (n : ℕ) :
    descPoch (a + c) n ≠ 0 := by
  rw [descPoch_eq_prod_range, Finset.prod_ne_zero_iff]
  intro j _
  have h := ha (c - j)
  push_cast at h
  simpa [add_sub_assoc] using h

theorem descPochZ_ne_zero {K : Type*} [Field K] {a : K} (ha : ∀ k : ℤ, a + k ≠ 0) (n : ℤ) :
    descPochZ a n ≠ 0 := by
  rw [descPochZ_def]
  split_ifs
  · have h := descPoch_add_int_ne_zero ha 0 n.toNat
    simpa using h
  · refine inv_ne_zero ?_
    have h := descPoch_add_int_ne_zero ha ((-n).toNat : ℤ) (-n).toNat
    rw [Int.cast_natCast] at h
    exact h

theorem descPochZ_add_one {K : Type*} [Field K] {a : K} (ha : ∀ k : ℤ, a + k ≠ 0) (n : ℤ) :
    descPochZ a (n + 1) = descPochZ a n * (a - n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, descPochZ_natCast, descPochZ_natCast,
      descPoch_succ_right]
    simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) :=
      ⟨(-n - 1).toNat, by omega⟩
    rw [hm]
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_one, neg_add_cancel, descPochZ_zero,
        descPochZ_neg_one, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
      have ha1 : a + 1 ≠ 0 := by simpa using ha 1
      field_simp
    | succ m =>
      have h1 : -((m + 1 + 1 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) := by omega
      rw [h1, descPochZ_neg_natCast, descPochZ_neg_natCast]
      have hsuc : descPoch (a + ((m + 1 + 1 : ℕ) : K)) (m + 1 + 1) =
          (a + ((m + 1 + 1 : ℕ) : K)) * descPoch (a + ((m + 1 : ℕ) : K)) (m + 1) := by
        rw [descPoch_succ_left]
        congr 2
        push_cast
        ring
      have hne1 : a + ((m + 1 + 1 : ℕ) : K) ≠ 0 := by
        convert ha (m + 2) using 1
        push_cast
        ring
      have hne2 : descPoch (a + ((m + 1 : ℕ) : K)) (m + 1) ≠ 0 := by
        convert descPoch_add_int_ne_zero ha (m + 1) (m + 1) using 2
        push_cast
        ring
      have hcast : a - ((-((m + 1 + 1 : ℕ) : ℤ) : ℤ) : K) = a + ((m + 1 + 1 : ℕ) : K) := by
        push_cast
        ring
      rw [hsuc, hcast]
      field_simp

theorem descPochZ_sub_one {K : Type*} [Field K] {a : K} (ha : ∀ k : ℤ, a + k ≠ 0) (n : ℤ) :
    descPochZ a (n - 1) = descPochZ a n / (a - ((n - 1 : ℤ) : K)) := by
  have h1 : descPochZ a ((n - 1) + 1) = descPochZ a (n - 1) * (a - ((n - 1 : ℤ) : K)) :=
    descPochZ_add_one ha (n - 1)
  rw [sub_add_cancel] at h1
  have hne : a - ((n - 1 : ℤ) : K) ≠ 0 := by
    have h := ha (-(n - 1))
    push_cast at h ⊢
    convert h using 1
    ring
  exact eq_div_of_mul_eq hne h1.symm

theorem descPochZ_add {K : Type*} [Field K] {a : K} (ha : ∀ k : ℤ, a + k ≠ 0) (p q : ℤ) :
    descPochZ a (p + q) = descPochZ a p * descPochZ (a - p) q := by
  have hap : ∀ k : ℤ, (a - p) + k ≠ 0 := by
    intro k
    have h := ha (k - p)
    push_cast at h ⊢
    convert h using 1
    ring
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [← add_assoc, descPochZ_add_one ha, ih, descPochZ_add_one hap, mul_assoc]
    congr 1
    push_cast
    ring
  | pred q ih =>
    rw [← add_sub_assoc, descPochZ_sub_one ha, ih, descPochZ_sub_one hap, mul_div_assoc]
    congr 2
    push_cast
    ring

theorem descPochZ_succ_left {K : Type*} [Field K] {a : K} (ha : ∀ k : ℤ, a + k ≠ 0) (n : ℤ) :
    descPochZ a (n + 1) = a * descPochZ (a - 1) n := by
  rw [add_comm n 1]
  simpa using descPochZ_add ha 1 n

/-- A shifted half-integer `z + 1/2 + k` is nonzero in characteristic zero. -/
theorem halfInt_add_intCast_ne_zero {K : Type*} [Field K] [CharZero K] (z k : ℤ) :
    ((z : K) + 1 / 2) + k ≠ 0 := by
  intro hzero
  have h2 : ((2 * z + 1 + 2 * k : ℤ) : K) = 0 := by
    push_cast
    linear_combination 2 * hzero
  have hZ : 2 * z + 1 + 2 * k = 0 := Int.cast_eq_zero.mp h2
  omega

/-- Over any field, `(RatFunc.X + RatFunc.C q) + k ≠ 0` for any constant `q` and integer `k`. -/
theorem ratFunc_X_add_C_add_intCast_ne_zero {K : Type*} [Field K] (q : K) (k : ℤ) :
    (RatFunc.X + RatFunc.C q : K⟮X⟯) + (k : K⟮X⟯) ≠ 0 := by
  have hpoly : (Polynomial.X + Polynomial.C (q + k) : Polynomial K) ≠ 0 :=
    Polynomial.X_add_C_ne_zero _
  have heq : (RatFunc.X + RatFunc.C q : K⟮X⟯) + (k : K⟮X⟯) =
      algebraMap (Polynomial K) K⟮X⟯ (Polynomial.X + Polynomial.C (q + k)) := by
    simp only [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_intCast]
    ring
  rw [heq]
  exact fun h => hpoly (RatFunc.algebraMap_injective K (h.trans (map_zero _).symm))

theorem ratFunc_X_add_halfInt_add_intCast_ne_zero {K : Type*} [Field K]
    (c k : ℤ) : (RatFunc.X + RatFunc.C ((c : K) + 1 / 2) : K⟮X⟯) + (k : K⟮X⟯) ≠ 0 :=
  ratFunc_X_add_C_add_intCast_ne_zero ((c : K) + 1 / 2) k

end DescPochZ

/-! ### Lemma 2: Half-integer tail sum -/

section Lemma2

private theorem descPoch_prod_int_ne_zero {K : Type*} [Field K] {z : K} {lo hi : ℤ}
    (hz : ∀ k : ℤ, lo ≤ k → k ≤ hi → z + k ≠ 0) (s : ℤ) (n : ℕ)
    (hs_hi : s ≤ hi) (hs_lo : lo ≤ s - n + 1) :
    descPoch (z + s) n ≠ 0 := by
  rw [descPoch_eq_prod_range, Finset.prod_ne_zero_iff]
  intro j hj
  have hjlt : j < n := Finset.mem_range.mp hj
  have hmem := hz (s - j) (by omega) (by omega)
  push_cast at hmem
  simpa [add_sub_assoc] using hmem

/-- Finite rational-function sum of falling-factorial quotients over `t ∈ [a, max a b]`:
$\sum_{t=a}^{\max(a,b)} \frac{(b+t)_{2t}}{(z+t)_{2t+2}} =
\frac{(b+a)_{2a}}{(z+b)(z+a-1)_{2a}(z-b-1)}$ whenever $z + k \ne 0$ for all integer shifts
$k \in [-b-1, \max(a,b)]$. -/
theorem lem2_finset {K : Type*} [Field K] (a b : ℕ) {z : K}
    (hz : ∀ k : ℤ, -(b : ℤ) - 1 ≤ k → k ≤ max (a : ℤ) b → z + k ≠ 0) :
    ∑ t ∈ Finset.Icc a (max a b),
      descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) =
    descPoch ((b + a : ℕ) : K) (2 * a) /
      ((z + b) * descPoch (z + a - 1) (2 * a) * (z - b - 1)) := by
  by_cases hba : b < a
  · have hleft : ∑ t ∈ Finset.Icc a (max a b),
        descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hat : a ≤ t := (Finset.mem_Icc.mp ht).1
      rw [descPoch_eq_zero_of_nat_lt (by omega : b + t < 2 * t), zero_div]
    rw [hleft, descPoch_eq_zero_of_nat_lt (by omega : b + a < 2 * a), zero_div]
  · have hab : a ≤ b := Nat.le_of_not_lt hba
    rw [Nat.max_eq_right hab]
    have hz' : ∀ k : ℤ, -(b : ℤ) - 1 ≤ k → k ≤ b → z + k ≠ 0 := by
      intro k hk1 hk2
      exact hz k hk1 (hk2.trans (le_max_right _ _))
    have hmain : ∀ d a : ℕ, a ≤ b → b - a = d →
        ∑ t ∈ Finset.Icc a b,
          descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) =
        descPoch ((b + a : ℕ) : K) (2 * a) /
          ((z + b) * descPoch (z + a - 1) (2 * a) * (z - b - 1)) := by
      intro d
      induction d with
      | zero =>
        intro a' ha' hd'
        have eq_ab : a' = b := by omega
        subst a'
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hden : descPoch (z + b) (2 * b + 2) =
            (z + b) * descPoch (z + b - 1) (2 * b) * (z - b - 1) := by
          rw [descPoch_succ_left, descPoch_succ_right, mul_assoc]
          have hsub : z + b - 1 - (2 * b : ℕ) = z - b - 1 := by
            push_cast
            ring
          rw [hsub]
        rw [hden]
      | succ d ih =>
        intro a' ha' hd'
        have hlt : a' < b := by omega
        have hsplit : ∑ t ∈ Finset.Icc a' b,
            descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) =
            descPoch ((b + a' : ℕ) : K) (2 * a') / descPoch (z + a') (2 * a' + 2) +
            ∑ t ∈ Finset.Icc (a' + 1) b,
              descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) := by
          rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
          exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
        rw [hsplit, ih (a' + 1) (by omega) (by omega)]
        have hnum : descPoch ((b + (a' + 1) : ℕ) : K) (2 * (a' + 1)) =
            ((b + a' + 1 : ℕ) : K) * descPoch ((b + a' : ℕ) : K) (2 * a') *
              ((b : K) - a') := by
          have h2 : 2 * (a' + 1) = (2 * a' + 1) + 1 := by omega
          rw [h2, descPoch_succ_left, descPoch_succ_right]
          have h1 : ((b + (a' + 1) : ℕ) : K) - 1 = ((b + a' : ℕ) : K) := by
            push_cast
            ring
          have h3 : ((b + a' : ℕ) : K) - ((2 * a' : ℕ) : K) = (b : K) - a' := by
            push_cast
            ring
          rw [h1, h3]
          push_cast
          ring
        have hden1 : descPoch (z + ((a' + 1 : ℕ) : K) - 1) (2 * (a' + 1)) =
            descPoch (z + a') (2 * a' + 2) := by
          have h2 : 2 * (a' + 1) = 2 * a' + 2 := by omega
          have h3 : z + ((a' + 1 : ℕ) : K) - 1 = z + a' := by
            push_cast
            ring
          rw [h2, h3]
        have hden2 : descPoch (z + a') (2 * a' + 2) =
            (z + a') * descPoch (z + a' - 1) (2 * a') * (z - a' - 1) := by
          rw [descPoch_succ_left, descPoch_succ_right, mul_assoc]
          have hsub : z + a' - 1 - (2 * a' : ℕ) = z - a' - 1 := by
            push_cast
            ring
          rw [hsub]
        have hzb : z + b ≠ 0 := by simpa using hz' b (by omega) (le_refl _)
        have hzbm : z - b - 1 ≠ 0 := by
          have h := hz' (-(b : ℤ) - 1) (le_refl _) (by omega)
          push_cast at h
          simpa [sub_eq_add_neg, add_assoc] using h
        have hza : z + a' ≠ 0 := by simpa using hz' a' (by omega) (by omega)
        have hzam : z - a' - 1 ≠ 0 := by
          have h := hz' (-(a' : ℤ) - 1) (by omega) (by omega)
          push_cast at h
          simpa [sub_eq_add_neg, add_assoc] using h
        have hdp : descPoch (z + a' - 1) (2 * a') ≠ 0 := by
          have h := descPoch_prod_int_ne_zero hz' ((a' : ℤ) - 1) (2 * a') (by omega) (by omega)
          push_cast at h
          simpa [add_sub_assoc] using h
        rw [hnum, hden1, hden2]
        field_simp
        push_cast
        ring
    exact hmain (b - a) a hab rfl

/-- Infinite-sum (`tsum`) version of `lem2_finset`, since $(b + t)_{2t} = 0$ for all $t > b$. -/
theorem lem2_tsum {K : Type*} [Field K] [TopologicalSpace K]
    (a b : ℕ) {z : K}
    (hz : ∀ k : ℤ, -(b : ℤ) - 1 ≤ k → k ≤ max (a : ℤ) b → z + k ≠ 0) :
    (∑' t : ℕ, if a ≤ t then
      descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) else 0) =
    descPoch ((b + a : ℕ) : K) (2 * a) /
      ((z + b) * descPoch (z + a - 1) (2 * a) * (z - b - 1)) := by
  have hfin : ∀ t ∉ Finset.Icc a (max a b),
      (if a ≤ t then
        descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) else 0) = 0 := by
    intro t ht
    rw [Finset.mem_Icc, not_and_or] at ht
    rcases ht with hlt | hgt
    · exact ite_eq_right_iff.mpr fun h => (hlt h).elim
    · have hbt : b + t < 2 * t := by omega
      split_ifs
      · rw [descPoch_eq_zero_of_nat_lt hbt, zero_div]
      · rfl
  rw [tsum_eq_sum hfin]
  have hcongr : ∑ t ∈ Finset.Icc a (max a b),
      (if a ≤ t then
        descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) else 0) =
      ∑ t ∈ Finset.Icc a (max a b),
        descPoch ((b + t : ℕ) : K) (2 * t) / descPoch (z + t) (2 * t + 2) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    exact ite_eq_left_iff.mpr fun h => (h (Finset.mem_Icc.mp ht).1).elim
  rw [hcongr]
  exact lem2_finset a b hz

/-- `RatFunc ℚ` specialization of `lem2_finset` at `z = RatFunc.X + RatFunc.C q`. -/
theorem lem2_ratFunc_add_C (a b : ℕ) (q : ℚ) :
    ∑ t ∈ Finset.Icc a (max a b),
      descPoch ((b + t : ℕ) : RatFunc ℚ) (2 * t) /
        descPoch ((RatFunc.X + RatFunc.C q : RatFunc ℚ) + (t : RatFunc ℚ)) (2 * t + 2) =
    descPoch ((b + a : ℕ) : RatFunc ℚ) (2 * a) /
      (((RatFunc.X + RatFunc.C q : RatFunc ℚ) + (b : RatFunc ℚ)) *
        descPoch ((RatFunc.X + RatFunc.C q : RatFunc ℚ) + (a : RatFunc ℚ) - 1) (2 * a) *
        ((RatFunc.X + RatFunc.C q : RatFunc ℚ) - (b : RatFunc ℚ) - 1)) :=
  lem2_finset a b (z := (RatFunc.X + RatFunc.C q : RatFunc ℚ)) fun k _ _ =>
    ratFunc_X_add_C_add_intCast_ne_zero q k

/-- `RatFunc ℚ` specialization of `lem2_finset` at `z = RatFunc.X + RatFunc.C (1 / 2)`. -/
theorem lem2_ratFunc (a b : ℕ) :
    ∑ t ∈ Finset.Icc a (max a b),
      descPoch ((b + t : ℕ) : RatFunc ℚ) (2 * t) /
        descPoch ((RatFunc.X + RatFunc.C (1 / 2) : RatFunc ℚ) + (t : RatFunc ℚ)) (2 * t + 2) =
    descPoch ((b + a : ℕ) : RatFunc ℚ) (2 * a) /
      (((RatFunc.X + RatFunc.C (1 / 2) : RatFunc ℚ) + (b : RatFunc ℚ)) *
        descPoch ((RatFunc.X + RatFunc.C (1 / 2) : RatFunc ℚ) + (a : RatFunc ℚ) - 1) (2 * a) *
        ((RatFunc.X + RatFunc.C (1 / 2) : RatFunc ℚ) - (b : RatFunc ℚ) - 1)) :=
  lem2_ratFunc_add_C a b (1 / 2)

end Lemma2

/-! ### Auxiliary sums $G_{i,m,k,t}$, $U_{i,m,k,l}$, $N_{i,m,k,l}$ and Lemma 3 -/

section Lemma3

/-- The falling-factorial summand $G_{i,m,k,t}(y)$ appearing in the half-integer specialization
expansion $U_{i,m,k,l}(y) = \sum_{t=l}^k G_{i,m,k,t}(y)$. -/
def termG {F : Type*} [Field F] (i : ℤ) (m k t : ℕ) (y : F) : F :=
  -descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
    descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
    descPoch ((m + t : ℕ) : F) m *
    descPoch ((k + t : ℕ) : F) (2 * t) *
    descPoch ((i + 2 * m + t : F) + 1 / 2) t *
    descPoch ((i + m + k : F) + 1 / 2) (k - t) *
    descPoch (y + m + k + 1 / 2) (k - t) *
    descPoch (y - m - t - 3 / 2) (k - t)

lemma termG_def {F : Type*} [Field F] (i : ℤ) (m k t : ℕ) (y : F) :
    termG i m k t y =
      -descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
        descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
        descPoch ((m + t : ℕ) : F) m *
        descPoch ((k + t : ℕ) : F) (2 * t) *
        descPoch ((i + 2 * m + t : F) + 1 / 2) t *
        descPoch ((i + m + k : F) + 1 / 2) (k - t) *
        descPoch (y + m + k + 1 / 2) (k - t) *
        descPoch (y - m - t - 3 / 2) (k - t) := by
  rfl

/-- The tail sum $U_{i,m,k,l} = \sum_{t=l}^k G_{i,m,k,t}$. -/
def partialU {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F) : F :=
  ∑ t ∈ Finset.Icc l k, termG i m k t y

lemma partialU_def {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F) :
    partialU i m k l y = ∑ t ∈ Finset.Icc l k, termG i m k t y := by
  rfl

@[simp]
theorem partialU_eq_zero_of_lt {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F)
    (h : k < l) : partialU i m k l y = 0 := by
  rw [partialU_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

theorem partialU_eq_termG_add {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F)
    (h : l ≤ k) : partialU i m k l y = termG i m k l y + partialU i m k (l + 1) y := by
  rw [partialU_def, partialU_def, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le h) (termG i m k · y)

/-- The recurrence residual $N_{i,m,k,l}(y)$ for the half-integer tail sums $U_{i,m,k,l}(y)$. -/
def termN {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F) : F :=
  -2 * partialU (i + 1) m k l y +
    (((k : F) + 1 / 2) ^ 2 + y ^ 2 - (i + m + 1) ^ 2 - (i : F) ^ 2) * partialU i m k l y -
    ((2 * (i : F) - 1) / (2 * m + 2)) * partialU (i - 1) (m + 1) k l y

lemma termN_def {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F) :
    termN i m k l y =
      -2 * partialU (i + 1) m k l y +
        (((k : F) + 1 / 2) ^ 2 + y ^ 2 - (i + m + 1) ^ 2 - (i : F) ^ 2) * partialU i m k l y -
        ((2 * (i : F) - 1) / (2 * m + 2)) * partialU (i - 1) (m + 1) k l y := by
  rfl

@[simp]
theorem termN_eq_zero_of_lt {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F)
    (h : k < l) : termN i m k l y = 0 := by
  simp [termN_def, h]

theorem termN_eq_add {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F) (h : l ≤ k) :
    termN i m k l y = termN i m k (l + 1) y +
      (-2 * termG (i + 1) m k l y +
        (((k : F) + 1 / 2) ^ 2 + y ^ 2 - (i + m + 1) ^ 2 - (i : F) ^ 2) * termG i m k l y -
        ((2 * (i : F) - 1) / (2 * m + 2)) * termG (i - 1) (m + 1) k l y) := by
  rw [termN_def, termN_def, partialU_eq_termG_add _ _ _ _ _ h,
    partialU_eq_termG_add _ _ _ _ _ h, partialU_eq_termG_add _ _ _ _ _ h]
  ring

private lemma halfInt_all_ne_zero {F : Type*} [Field F] [CharZero F] (c : ℤ) :
    ∀ n : ℤ, ((c : F) + 1 / 2) + n ≠ 0 :=
  fun n => halfInt_add_intCast_ne_zero c n

private lemma halfInt_sub_all_ne_zero {F : Type*} [Field F] [CharZero F] (c : ℤ) :
    ∀ n : ℤ, ((c : F) - 1 / 2) + n ≠ 0 := by
  intro n
  convert halfInt_all_ne_zero (F := F) (c - 1) n using 1
  push_cast
  ring

private lemma shift_half_all_ne_zero {F : Type*} [Field F] {y : F}
    (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (c : ℤ) :
    ∀ n : ℤ, (y + (c : F) + 1 / 2) + n ≠ 0 := by
  intro n
  convert hy (c + n) using 1
  push_cast
  ring

private lemma shift_sub_half_all_ne_zero {F : Type*} [Field F] [CharZero F] {y : F}
    (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (c : ℤ) :
    ∀ n : ℤ, (y + (c : F) - 1 / 2) + n ≠ 0 := by
  intro n
  convert hy (c - 1 + n) using 1
  push_cast
  field_simp
  ring

private lemma descPochZ_shift_left_eq {K : Type*} [Field K] {a : K}
    (ha : ∀ k : ℤ, a + k ≠ 0) (n : ℤ) :
    descPochZ (a + 1) n = (a + 1) * descPochZ a (n - 1) := by
  have ha1 : ∀ k : ℤ, (a + 1) + k ≠ 0 := by
    intro k
    convert ha (k + 1) using 1
    push_cast
    ring
  have h := descPochZ_succ_left ha1 (n - 1)
  rw [sub_add_cancel, add_sub_cancel_right] at h
  exact h

private lemma descPochZ_shift_left_two {K : Type*} [Field K] {a : K}
    (ha : ∀ k : ℤ, a + k ≠ 0) (n : ℤ) :
    descPochZ (a + 1) (n + 2) = (a + 1) * descPochZ a n * (a - n) := by
  rw [show n + 2 = (n + 1) + 1 by ring, descPochZ_shift_left_eq ha, add_sub_cancel_right,
    descPochZ_add_one ha, mul_assoc]

private lemma descPoch_sub_step {K : Type*} [Field K] {a : K}
    (ha : ∀ n : ℤ, a + n ≠ 0) {k l : ℕ} (hl : l ≤ k) :
    descPoch a (k - l) =
      descPochZ a ((k : ℤ) - l - 1) * (a - (((k : ℤ) - l - 1 : ℤ) : K)) := by
  conv_lhs =>
    rw [← descPochZ_natCast,
      show ((k - l : ℕ) : ℤ) = ((k : ℤ) - l - 1) + 1 by have := Int.ofNat_sub hl; omega,
      descPochZ_add_one ha]

private lemma descPoch_add_one_sub_step {K : Type*} [Field K] {a : K}
    (ha : ∀ n : ℤ, a + n ≠ 0) {k l : ℕ} (hl : l ≤ k) :
    descPoch (a + 1) (k - l) = (a + 1) * descPochZ a ((k : ℤ) - l - 1) := by
  conv_lhs =>
    rw [← descPochZ_natCast,
      show ((k - l : ℕ) : ℤ) = ((k : ℤ) - l - 1) + 1 by have := Int.ofNat_sub hl; omega,
      descPochZ_shift_left_eq ha, add_sub_cancel_right]

private lemma descPoch_l_step {K : Type*} [Field K] {a : K}
    (ha : ∀ n : ℤ, a + n ≠ 0) (l : ℕ) :
    descPoch a l = descPochZ a ((l : ℤ) - 1) * (a - (((l : ℤ) - 1 : ℤ) : K)) := by
  conv_lhs =>
    rw [← descPochZ_natCast, show (l : ℤ) = ((l : ℤ) - 1) + 1 by ring, descPochZ_add_one ha]

private lemma descPoch_add_one_l_step {K : Type*} [Field K] {a : K}
    (ha : ∀ n : ℤ, a + n ≠ 0) (l : ℕ) :
    descPoch (a + 1) l = (a + 1) * descPochZ a ((l : ℤ) - 1) := by
  conv_lhs =>
    rw [← descPochZ_natCast, show (l : ℤ) = ((l : ℤ) - 1) + 1 by ring,
      descPochZ_shift_left_eq ha, add_sub_cancel_right]

private def baseC {F : Type*} [Field F] (i : ℤ) (m k l : ℕ) (y : F) : F :=
  (descPoch ((m + l : ℕ) : F) m / (m + 1)) *
    descPoch ((k + l : ℕ) : F) (2 * l) *
    descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
    descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) *
    descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) *
    descPochZ (y + m + k + 1 / 2) ((k : ℤ) - l - 1) *
    descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
    descPochZ (y - m - l - 5 / 2) ((k : ℤ) - l - 1)

private lemma termN_poly_bracket {F : Type*} [Field F] [CharZero F] (i m k l y : F) :
    ((m + l + 1) * (k + l + 1) * (k - l) * (i + 2 * m + l + 3 / 2) *
        ((y ^ 2 - i ^ 2) * (i + 3 * m + l + 7 / 2) +
          (i + m + l + 3 / 2) * (i + m - k + 1 / 2) * (i + m + k + 3 / 2)) +
      2 * (m + 1) * (i + 1 / 2) * (-i - m + k - 1 / 2) *
        (i + 2 * m + l + 3 / 2) * (i + m + k + 3 / 2) *
        (y + m + l + 3 / 2) * (y - m - l - 3 / 2) -
      ((k + 1 / 2) ^ 2 + y ^ 2 - (i + m + 1) ^ 2 - i ^ 2) *
        (m + 1) * (i + 2 * m + 3 / 2) * (i + m + l + 3 / 2) *
        (y + m + l + 3 / 2) * (y - m - l - 3 / 2) +
      (m + l + 1) * (y + m - k + 1 / 2) * (y - m + k - 1 / 2) *
        (i + 2 * m + l + 3 / 2) * (i + m + l + 3 / 2) *
        (y + m + k + 3 / 2) * (y - m - k - 3 / 2)) =
    l * (i + m + l + 3 / 2) * (y + m + l + 3 / 2) * (y - m - l - 3 / 2) *
      ((y ^ 2 - i ^ 2) * (i + 3 * m + l + 5 / 2) +
        (i + m + l + 1 / 2) * (i + m - k + 1 / 2) * (i + m + k + 3 / 2)) := by
  field_simp
  ring

private lemma halfInt_f_ne {F : Type*} [Field F] [CharZero F] (c : ℤ) {a : F}
    (ha : a = (c : F) + 1 / 2) : ∀ n : ℤ, a + n ≠ 0 := by
  intro n
  rw [ha]
  exact halfInt_all_ne_zero c n

private lemma shift_half_f_ne {F : Type*} [Field F] {y : F}
    (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (c : ℤ) {a : F}
    (ha : a = y + (c : F) + 1 / 2) : ∀ n : ℤ, a + n ≠ 0 := by
  intro n
  rw [ha]
  exact shift_half_all_ne_zero hy c n

private lemma shift_sub_half_f_ne {F : Type*} [Field F] [CharZero F] {y : F}
    (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (c : ℤ) {a : F}
    (ha : a = y + (c : F) - 1 / 2) : ∀ n : ℤ, a + n ≠ 0 := by
  intro n
  rw [ha]
  exact shift_sub_half_all_ne_zero hy c n

private lemma descPoch_y_add_mk_half {F : Type*} [Field F] [CharZero F]
    (m k l : ℕ) {y : F} (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (hl : l ≤ k) :
    descPoch (y + m + k + 1 / 2) (k - l) =
      descPochZ (y + m + k + 1 / 2) ((k : ℤ) - l - 1) * (y + m + l + 3 / 2) := by
  rw [descPoch_sub_step (shift_half_f_ne hy (m + k) (by push_cast; ring)) hl]
  congr 1
  push_cast; ring

private lemma descPoch_y_sub_ml_half {F : Type*} [Field F] [CharZero F]
    (m k l : ℕ) {y : F} (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (hl : l ≤ k) :
    descPoch (y - m - l - 3 / 2) (k - l) =
      (y - m - l - 3 / 2) * descPochZ (y - m - l - 5 / 2) ((k : ℤ) - l - 1) := by
  have hb : y - m - l - 3 / 2 = (y - m - l - 5 / 2) + 1 := by ring
  rw [hb, descPoch_add_one_sub_step (shift_sub_half_f_ne hy (-(m : ℤ) - l - 2)
    (by push_cast; field_simp; ring)) hl]

private lemma termG_succ_i_factor {F : Type*} [Field F] [CharZero F]
    (i : ℤ) (m k l : ℕ) {y : F} (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (hl : l ≤ k) :
    -2 * termG (i + 1) m k l y =
      baseC i m k l y * (2 * ((m : F) + 1) * ((i : F) + 1 / 2) * (-(i : F) - m + k - 1 / 2) *
        ((i : F) + 2 * m + l + 3 / 2) * ((i : F) + m + k + 3 / 2) *
        (y + m + l + 3 / 2) * (y - m - l - 3 / 2)) := by
  have hm1_ne : (m : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hi_f : descPochZ (((i + 1 : ℤ) : F) - 1 / 2) (2 * (i + 1) + m - k) =
      ((i : F) + 1 / 2) * descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
        (-(i : F) - m + k - 1 / 2) := by
    have hb : ((i + 1 : ℤ) : F) - 1 / 2 = ((i : F) - 1 / 2) + 1 := by push_cast; ring
    have he : 2 * (i + 1) + (m : ℤ) - k = (2 * i + m - k) + 2 := by ring
    rw [hb, he, descPochZ_shift_left_two (halfInt_sub_all_ne_zero i)]
    congr 1
    · congr 1; ring
    · push_cast; ring
  have hi2_f : descPoch (((i + 1 : ℤ) + 2 * m + l : F) + 1 / 2) l =
      ((i : F) + 2 * m + l + 3 / 2) *
        descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) := by
    have hb : ((i + 1 : ℤ) + 2 * m + l : F) + 1 / 2 = ((i + 2 * m + l : F) + 1 / 2) + 1 := by
      push_cast; ring
    rw [hb, descPoch_add_one_l_step (halfInt_f_ne (i + 2 * m + l) (by push_cast; ring))]
    congr 1; ring
  have himk_f : descPoch (((i + 1 : ℤ) + m + k : F) + 1 / 2) (k - l) =
      ((i : F) + m + k + 3 / 2) * descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) := by
    have hb : ((i + 1 : ℤ) + m + k : F) + 1 / 2 = ((i + m + k : F) + 1 / 2) + 1 := by
      push_cast; ring
    rw [hb, descPoch_add_one_sub_step (halfInt_f_ne (i + m + k) (by push_cast; ring)) hl]
    congr 1; ring
  have hymk_f := descPoch_y_add_mk_half m k l hy hl
  have hyml_f := descPoch_y_sub_ml_half m k l hy hl
  rw [termG_def, hi_f, hi2_f, himk_f, hymk_f, hyml_f, baseC]
  have hc : (descPoch ((m + l : ℕ) : F) m / (m + 1)) * ((m : F) + 1) =
      descPoch ((m + l : ℕ) : F) m := div_mul_cancel₀ _ hm1_ne
  calc
    _ = ((descPoch ((m + l : ℕ) : F) m / (m + 1)) * ((m : F) + 1)) *
          descPoch ((k + l : ℕ) : F) (2 * l) *
          descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
          descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) *
          descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) *
          descPochZ (y + m + k + 1 / 2) ((k : ℤ) - l - 1) *
          descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
          descPochZ (y - m - l - 5 / 2) ((k : ℤ) - l - 1) *
          (2 * ((i : F) + 1 / 2) * (-(i : F) - m + k - 1 / 2) *
            ((i : F) + 2 * m + l + 3 / 2) * ((i : F) + m + k + 3 / 2) *
            (y + m + l + 3 / 2) * (y - m - l - 3 / 2)) := by
        rw [hc]
        push_cast
        ring
    _ = _ := by
        ring

private lemma termG_curr_factor {F : Type*} [Field F] [CharZero F]
    (i : ℤ) (m k l : ℕ) {y : F} (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (hl : l ≤ k) :
    termG i m k l y =
      baseC i m k l y * (-((m : F) + 1) * ((i : F) + 2 * m + 3 / 2) * ((i : F) + m + l + 3 / 2) *
        (y + m + l + 3 / 2) * (y - m - l - 3 / 2)) := by
  have hm1_ne : (m : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hi2_f : descPoch ((i + 2 * m + l : F) + 1 / 2) l =
      descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) * ((i : F) + 2 * m + 3 / 2) := by
    rw [descPoch_l_step (halfInt_f_ne (i + 2 * m + l) (by push_cast; ring))]
    congr 1
    push_cast; ring
  have himk_f : descPoch ((i + m + k : F) + 1 / 2) (k - l) =
      descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) * ((i : F) + m + l + 3 / 2) := by
    rw [descPoch_sub_step (halfInt_f_ne (i + m + k) (by push_cast; ring)) hl]
    congr 1
    push_cast; ring
  have hymk_f := descPoch_y_add_mk_half m k l hy hl
  have hyml_f := descPoch_y_sub_ml_half m k l hy hl
  rw [termG_def, hi2_f, himk_f, hymk_f, hyml_f, baseC]
  have hc : (descPoch ((m + l : ℕ) : F) m / (m + 1)) * ((m : F) + 1) =
      descPoch ((m + l : ℕ) : F) m := div_mul_cancel₀ _ hm1_ne
  calc
    _ = ((descPoch ((m + l : ℕ) : F) m / (m + 1)) * ((m : F) + 1)) *
          descPoch ((k + l : ℕ) : F) (2 * l) *
          descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
          descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) *
          descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) *
          descPochZ (y + m + k + 1 / 2) ((k : ℤ) - l - 1) *
          descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
          descPochZ (y - m - l - 5 / 2) ((k : ℤ) - l - 1) *
          (-((i : F) + 2 * m + 3 / 2) * ((i : F) + m + l + 3 / 2) *
            (y + m + l + 3 / 2) * (y - m - l - 3 / 2)) := by
        rw [hc]
        push_cast
        ring
    _ = _ := by
        ring

private lemma termG_pred_i_factor {F : Type*} [Field F] [CharZero F]
    (i : ℤ) (m k l : ℕ) {y : F} (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (hl : l ≤ k) :
    ((2 * (i : F) - 1) / (2 * m + 2)) * termG (i - 1) (m + 1) k l y =
      baseC i m k l y * (-(((m : F) + l + 1) * (y + m - k + 1 / 2) * (y - m + k - 1 / 2) *
        ((i : F) + 2 * m + l + 3 / 2) * ((i : F) + m + l + 3 / 2) *
        (y + m + k + 3 / 2) * (y - m - k - 3 / 2))) := by
  have hi_f : ((i : F) - 1 / 2) *
      descPochZ (((i - 1 : ℤ) : F) - 1 / 2) (2 * (i - 1) + ((m + 1 : ℕ) : ℤ) - k) =
      descPochZ ((i : F) - 1 / 2) (2 * i + m - k) := by
    have hb : ((i - 1 : ℤ) : F) - 1 / 2 = ((i : F) - 1 / 2) - 1 := by push_cast; ring
    have he : 2 * (i - 1) + ((m + 1 : ℕ) : ℤ) - k = (2 * i + m - k) - 1 := by push_cast; ring
    rw [hb, he, ← descPochZ_succ_left (halfInt_sub_all_ne_zero i), sub_add_cancel]
  have hymk_sub_f :
      descPochZ (y + ((m + 1 : ℕ) : F) - k - 1 / 2) (2 * ((m + 1 : ℕ) : ℤ) - 2 * k) =
      (y + m - k + 1 / 2) * (y - m + k - 1 / 2) *
        descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) := by
    have hb : y + ((m + 1 : ℕ) : F) - k - 1 / 2 = (y + m - k - 1 / 2) + 1 := by push_cast; ring
    have he : 2 * ((m + 1 : ℕ) : ℤ) - 2 * k = (2 * (m : ℤ) - 2 * k) + 2 := by push_cast; ring
    rw [hb, he, descPochZ_shift_left_two
      (shift_sub_half_f_ne hy ((m : ℤ) - k) (by push_cast; ring))]
    have h1 : y + (m : F) - k - 1 / 2 + 1 = y + m - k + 1 / 2 := by ring
    have h2 : y + (m : F) - k - 1 / 2 - ((2 * (m : ℤ) - 2 * k : ℤ) : F) =
        y - m + k - 1 / 2 := by
      push_cast; ring
    rw [h1, h2]
    ring
  have hm_f : descPoch (((m + 1) + l : ℕ) : F) (m + 1) =
      ((m : F) + l + 1) * descPoch ((m + l : ℕ) : F) m := by
    rw [descPoch_succ_left]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have hi2_f : descPoch (((i - 1 : ℤ) + 2 * ((m + 1 : ℕ) : F) + l : F) + 1 / 2) l =
      ((i : F) + 2 * m + l + 3 / 2) *
        descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) := by
    have hb : ((i - 1 : ℤ) + 2 * ((m + 1 : ℕ) : F) + l : F) + 1 / 2 =
        ((i + 2 * m + l : F) + 1 / 2) + 1 := by
      push_cast; ring
    rw [hb, descPoch_add_one_l_step (halfInt_f_ne (i + 2 * m + l) (by push_cast; ring))]
    congr 1; ring
  have himk_f : descPoch (((i - 1 : ℤ) + ((m + 1 : ℕ) : F) + k : F) + 1 / 2) (k - l) =
      descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) * ((i : F) + m + l + 3 / 2) := by
    have hb : ((i - 1 : ℤ) + ((m + 1 : ℕ) : F) + k : F) + 1 / 2 = (i + m + k : F) + 1 / 2 := by
      push_cast; ring
    rw [hb, descPoch_sub_step (halfInt_f_ne (i + m + k) (by push_cast; ring)) hl]
    congr 1; push_cast; ring
  have hymk_f : descPoch (y + ((m + 1 : ℕ) : F) + k + 1 / 2) (k - l) =
      (y + m + k + 3 / 2) * descPochZ (y + m + k + 1 / 2) ((k : ℤ) - l - 1) := by
    have hb : y + ((m + 1 : ℕ) : F) + k + 1 / 2 = (y + m + k + 1 / 2) + 1 := by push_cast; ring
    rw [hb, descPoch_add_one_sub_step (shift_half_f_ne hy (m + k) (by push_cast; ring)) hl]
    ring
  have hyml_f : descPoch (y - ((m + 1 : ℕ) : F) - l - 3 / 2) (k - l) =
      descPochZ (y - m - l - 5 / 2) ((k : ℤ) - l - 1) * (y - m - k - 3 / 2) := by
    have hb : y - ((m + 1 : ℕ) : F) - l - 3 / 2 = y - m - l - 5 / 2 := by push_cast; ring
    rw [hb, descPoch_sub_step (shift_sub_half_f_ne hy (-(m : ℤ) - l - 2)
      (by push_cast; field_simp; ring)) hl]
    congr 1; push_cast; field_simp; ring
  have hratio : (2 * (i : F) - 1) / (2 * m + 2) = ((i : F) - 1 / 2) / ((m : F) + 1) := by
    field_simp
  rw [termG_def, hymk_sub_f, hm_f, hi2_f, himk_f, hymk_f, hyml_f, hratio, baseC]
  have hi_f' :
      ((i : F) - 1 / 2) / ((m : F) + 1) *
        descPochZ (((i - 1 : ℤ) : F) - 1 / 2) (2 * (i - 1) + ((m + 1 : ℕ) : ℤ) - k) =
      descPochZ ((i : F) - 1 / 2) (2 * i + m - k) / ((m : F) + 1) := by
    rw [← hi_f]; ring
  calc
    _ = -((((i : F) - 1 / 2) / ((m : F) + 1) *
          descPochZ (((i - 1 : ℤ) : F) - 1 / 2) (2 * (i - 1) + ((m + 1 : ℕ) : ℤ) - k)) *
          descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
          descPoch ((m + l : ℕ) : F) m * descPoch ((k + l : ℕ) : F) (2 * l) *
          descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) *
          descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) *
          descPochZ (y + m + k + 1 / 2) ((k : ℤ) - l - 1) *
          descPochZ (y - m - l - 5 / 2) ((k : ℤ) - l - 1) *
          (((m : F) + l + 1) * (y + m - k + 1 / 2) * (y - m + k - 1 / 2) *
            ((i : F) + 2 * m + l + 3 / 2) * ((i : F) + m + l + 3 / 2) *
            (y + m + k + 3 / 2) * (y - m - k - 3 / 2))) := by
        push_cast; ring
    _ = _ := by rw [hi_f']; ring

private lemma termN_rhs_factor {F : Type*} [Field F] [CharZero F]
    (i : ℤ) (m k l : ℕ) {y : F} (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) (hl : l ≤ k) :
    (descPoch ((m + l : ℕ) : F) (m + 1) / (m + 1)) *
      descPoch ((k + l : ℕ) : F) (2 * l) *
      descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
      descPoch ((i + m + k : F) + 1 / 2) (k - l) *
      descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) *
      descPoch (y + m + k + 1 / 2) (k - l) *
      descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
      descPoch (y - m - l - 3 / 2) (k - l) *
      ((y ^ 2 - (i : F) ^ 2) * (i + 3 * m + l + 5 / 2) +
        (i + m + l + 1 / 2) * (i + m - k + 1 / 2) * (i + m + k + 3 / 2)) =
    baseC i m k l y * ((l : F) * ((i : F) + m + l + 3 / 2) * (y + m + l + 3 / 2) *
      (y - m - l - 3 / 2) *
      ((y ^ 2 - (i : F) ^ 2) * ((i : F) + 3 * m + l + 5 / 2) +
        ((i : F) + m + l + 1 / 2) * ((i : F) + m - k + 1 / 2) *
          ((i : F) + m + k + 3 / 2))) := by
  have hm_f : descPoch ((m + l : ℕ) : F) (m + 1) = descPoch ((m + l : ℕ) : F) m * (l : F) := by
    rw [descPoch_succ_right]; congr 1; push_cast; ring
  have himk_f : descPoch ((i + m + k : F) + 1 / 2) (k - l) =
      descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) * ((i : F) + m + l + 3 / 2) := by
    rw [descPoch_sub_step (halfInt_f_ne (i + m + k) (by push_cast; ring)) hl]
    congr 1; push_cast; ring
  have hymk_f := descPoch_y_add_mk_half m k l hy hl
  have hyml_f := descPoch_y_sub_ml_half m k l hy hl
  rw [hm_f, himk_f, hymk_f, hyml_f, baseC]
  push_cast
  ring

private lemma termN_succ_factor {F : Type*} [Field F] [CharZero F]
    (i : ℤ) (m k l : ℕ) (y : F) (hlt : l < k) :
    (descPoch ((m + (l + 1) : ℕ) : F) (m + 1) / (m + 1)) *
      descPoch ((k + (l + 1) : ℕ) : F) (2 * (l + 1)) *
      descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
      descPoch ((i + m + k : F) + 1 / 2) (k - (l + 1)) *
      descPochZ ((i + 2 * m + ((l + 1 : ℕ) : F)) + 1 / 2) (((l + 1 : ℕ) : ℤ) - 1) *
      descPoch (y + m + k + 1 / 2) (k - (l + 1)) *
      descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
      descPoch (y - m - ((l + 1 : ℕ) : F) - 3 / 2) (k - (l + 1)) *
      ((y ^ 2 - (i : F) ^ 2) * (i + 3 * m + ((l + 1 : ℕ) : F) + 5 / 2) +
        (i + m + ((l + 1 : ℕ) : F) + 1 / 2) * (i + m - k + 1 / 2) * (i + m + k + 3 / 2)) =
    baseC i m k l y * (((m : F) + l + 1) * (k + l + 1) * ((k : F) - l) *
      ((i : F) + 2 * m + l + 3 / 2) *
      ((y ^ 2 - (i : F) ^ 2) * ((i : F) + 3 * m + l + 7 / 2) +
        ((i : F) + m + l + 3 / 2) * ((i : F) + m - k + 1 / 2) *
          ((i : F) + m + k + 3 / 2))) := by
  have hm_f : descPoch ((m + (l + 1) : ℕ) : F) (m + 1) =
      ((m : F) + l + 1) * descPoch ((m + l : ℕ) : F) m := by
    rw [descPoch_succ_left]; congr 1; · push_cast; ring
    · congr 1; push_cast; ring
  have hk_f : descPoch ((k + (l + 1) : ℕ) : F) (2 * (l + 1)) =
      ((k : F) + l + 1) * descPoch ((k + l : ℕ) : F) (2 * l) * ((k : F) - l) := by
    rw [show 2 * (l + 1) = (2 * l + 1) + 1 by omega, descPoch_succ_left, descPoch_succ_right]
    have hs1 : ((k + (l + 1) : ℕ) : F) - 1 = ((k + l : ℕ) : F) := by push_cast; ring
    have hs2 : ((k + l : ℕ) : F) - (2 * l : ℕ) = (k : F) - l := by push_cast; ring
    rw [hs1, hs2]
    push_cast; ring
  have hi2_f : descPochZ ((i + 2 * m + ((l + 1 : ℕ) : F)) + 1 / 2) (((l + 1 : ℕ) : ℤ) - 1) =
      ((i : F) + 2 * m + l + 3 / 2) *
        descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) := by
    have hb : (i + 2 * m + ((l + 1 : ℕ) : F)) + 1 / 2 = ((i + 2 * m + l : F) + 1 / 2) + 1 := by
      push_cast; ring
    have he : (((l + 1 : ℕ) : ℤ) - 1) = (l : ℤ) := by omega
    rw [hb, he, descPochZ_shift_left_eq (halfInt_f_ne (i + 2 * m + l) (by push_cast; ring))]
    congr 1; ring
  have hkl : ((k - (l + 1) : ℕ) : ℤ) = (k : ℤ) - l - 1 := by
    have := Int.ofNat_sub hlt; omega
  have himk_f : descPoch ((i + m + k : F) + 1 / 2) (k - (l + 1)) =
      descPochZ ((i + m + k : F) + 1 / 2) ((k : ℤ) - l - 1) := by
    rw [← descPochZ_natCast, hkl]
  have hymk_f : descPoch (y + m + k + 1 / 2) (k - (l + 1)) =
      descPochZ (y + m + k + 1 / 2) ((k : ℤ) - l - 1) := by
    rw [← descPochZ_natCast, hkl]
  have hyml_f : descPoch (y - m - ((l + 1 : ℕ) : F) - 3 / 2) (k - (l + 1)) =
      descPochZ (y - m - l - 5 / 2) ((k : ℤ) - l - 1) := by
    have hb : y - m - ((l + 1 : ℕ) : F) - 3 / 2 = y - m - l - 5 / 2 := by
      push_cast; field_simp; ring
    rw [hb, ← descPochZ_natCast, hkl]
  rw [hm_f, hk_f, hi2_f, himk_f, hymk_f, hyml_f, baseC]
  push_cast
  ring

/-- Closed-form factorization of the recurrence residual $N_{i,m,k,l}(y)$ for all $l \in \mathbb{N}$
whenever $y + n + 1/2 \ne 0$ for all $n \in \mathbb{Z}$. -/
theorem termN_eq {F : Type*} [Field F] [CharZero F] (i : ℤ) (m k l : ℕ) {y : F}
    (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) :
    termN i m k l y =
      (descPoch ((m + l : ℕ) : F) (m + 1) / (m + 1)) *
      descPoch ((k + l : ℕ) : F) (2 * l) *
      descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
      descPoch ((i + m + k : F) + 1 / 2) (k - l) *
      descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) *
      descPoch (y + m + k + 1 / 2) (k - l) *
      descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
      descPoch (y - m - l - 3 / 2) (k - l) *
      ((y ^ 2 - (i : F) ^ 2) * (i + 3 * m + l + 5 / 2) +
        (i + m + l + 1 / 2) * (i + m - k + 1 / 2) * (i + m + k + 3 / 2)) := by
  by_cases hl : l ≤ k
  · suffices hmain : ∀ d l : ℕ, l ≤ k → k - l = d →
        termN i m k l y =
          (descPoch ((m + l : ℕ) : F) (m + 1) / (m + 1)) *
          descPoch ((k + l : ℕ) : F) (2 * l) *
          descPochZ ((i : F) - 1 / 2) (2 * i + m - k) *
          descPoch ((i + m + k : F) + 1 / 2) (k - l) *
          descPochZ ((i + 2 * m + l : F) + 1 / 2) ((l : ℤ) - 1) *
          descPoch (y + m + k + 1 / 2) (k - l) *
          descPochZ (y + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) *
          descPoch (y - m - l - 3 / 2) (k - l) *
          ((y ^ 2 - (i : F) ^ 2) * (i + 3 * m + l + 5 / 2) +
            (i + m + l + 1 / 2) * (i + m - k + 1 / 2) * (i + m + k + 3 / 2)) by
      exact hmain (k - l) l hl rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro l hl hd
      have hN_succ : termN i m k (l + 1) y =
          baseC i m k l y * (((m : F) + l + 1) * (k + l + 1) * ((k : F) - l) *
            ((i : F) + 2 * m + l + 3 / 2) *
            ((y ^ 2 - (i : F) ^ 2) * ((i : F) + 3 * m + l + 7 / 2) +
              ((i : F) + m + l + 3 / 2) * ((i : F) + m - k + 1 / 2) *
                ((i : F) + m + k + 3 / 2))) := by
        by_cases hlk : l = k
        · subst hlk
          rw [termN_eq_zero_of_lt i m l (l + 1) y (Nat.lt_succ_self l), sub_self]
          ring
        · have hlt : l < k := lt_of_le_of_ne hl hlk
          rw [ih (k - (l + 1)) (by omega) (l + 1) hlt rfl]
          exact termN_succ_factor i m k l y hlt
      rw [termN_eq_add _ _ _ _ _ hl, hN_succ, termG_succ_i_factor i m k l hy hl,
        termG_curr_factor i m k l hy hl, termG_pred_i_factor i m k l hy hl,
        termN_rhs_factor i m k l hy hl]
      calc
        _ = baseC i m k l y * (
              (((m : F) + l + 1) * (k + l + 1) * ((k : F) - l) * ((i : F) + 2 * m + l + 3 / 2) *
                  ((y ^ 2 - (i : F) ^ 2) * ((i : F) + 3 * m + l + 7 / 2) +
                    ((i : F) + m + l + 3 / 2) * ((i : F) + m - k + 1 / 2) *
                      ((i : F) + m + k + 3 / 2)) +
                2 * ((m : F) + 1) * ((i : F) + 1 / 2) * (-(i : F) - m + k - 1 / 2) *
                  ((i : F) + 2 * m + l + 3 / 2) * ((i : F) + m + k + 3 / 2) *
                  (y + m + l + 3 / 2) * (y - m - l - 3 / 2) -
                (((k : F) + 1 / 2) ^ 2 + y ^ 2 - ((i : F) + m + 1) ^ 2 - (i : F) ^ 2) *
                  ((m : F) + 1) * ((i : F) + 2 * m + 3 / 2) * ((i : F) + m + l + 3 / 2) *
                  (y + m + l + 3 / 2) * (y - m - l - 3 / 2) +
                ((m : F) + l + 1) * (y + m - k + 1 / 2) * (y - m + k - 1 / 2) *
                  ((i : F) + 2 * m + l + 3 / 2) * ((i : F) + m + l + 3 / 2) *
                  (y + m + k + 3 / 2) * (y - m - k - 3 / 2))) := by
            ring
        _ = _ := by
            congr 1
            exact termN_poly_bracket (i : F) (m : F) (k : F) (l : F) y
  · have hlt : k < l := Nat.lt_of_not_le hl
    have hzero : descPoch ((k + l : ℕ) : F) (2 * l) = 0 :=
      descPoch_eq_zero_of_nat_lt (by omega : k + l < 2 * l)
    rw [termN_eq_zero_of_lt i m k l y hlt, hzero, mul_zero, zero_mul, zero_mul, zero_mul,
      zero_mul, zero_mul, zero_mul, zero_mul]

/-- At $l = 0$, the recurrence residual $N_{i,m,k,0}$ vanishes identically. -/
theorem termN_zero_eq_zero {F : Type*} [Field F] [CharZero F] (i : ℤ) (m k : ℕ) {y : F}
    (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) : termN i m k 0 y = 0 := by
  rw [termN_eq i m k 0 hy]
  have hzero : descPoch ((m + 0 : ℕ) : F) (m + 1) = 0 :=
    descPoch_eq_zero_of_nat_lt (Nat.lt_succ_self m)
  rw [hzero, zero_div, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul,
    zero_mul]

/-- Specialization of `termN_zero_eq_zero` to $y = X \in \mathbb{Q}(X)$. -/
theorem termN_zero_eq_zero_ratFunc (i : ℤ) (m k : ℕ) :
    termN i m k 0 (RatFunc.X : RatFunc ℚ) = 0 := by
  refine termN_zero_eq_zero i m k fun n => ?_
  have h := ratFunc_X_add_halfInt_add_intCast_ne_zero (K := ℚ) 0 n
  have hc : RatFunc.C (((0 : ℤ) : ℚ) + 1 / 2) = (1 / 2 : RatFunc ℚ) := by simp
  rw [hc] at h
  convert h using 1
  ring

end Lemma3

end

end Papers.arxiv_2311_09045
