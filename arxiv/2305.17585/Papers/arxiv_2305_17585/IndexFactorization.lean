module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-$b$ Index Factorization, Canonical Bijections, and Multiset Dualities

This module formalizes the base-$b$ index factorization foundations and Section 1 multiset
duality ($C_b, D_b, E_b$) of C. Vignat and M. Milgram, *"Curious multisection identities by
index factorization"* (`arXiv:2305.17585`, `main.tex`, Section 1,
lines 120–196):

1. Base-$b$ valuation decomposition (`eq_divMaxPow_mul_pow`, `divMaxPow_pos`,
   `not_dvd_divMaxPow`, `multiplicity_eq_of_eq_mul_pow`, `divMaxPow_eq_of_eq_mul_pow`,
   `multiplicity_mul_pow`, `divMaxPow_mul_pow`).
2. Canonical index bijections (`baseFactorEquiv`, `baseMulEquiv`, `baseTruncFactorEquiv`) and
   valuation partition (`valuationPartitionSet`).
3. Finite-cutoff multiset dualities ($C_b^{\le N} = \{1, \dots, N\}$,
   $D_b^{\le N} = E_b^{\le N}$) and infinite fiber cardinalities (`multisetC`, `multisetD`,
   `multisetE`, `card_baseFactorFiber`, `card_baseMulFiber`).
-/

@[expose] public section

namespace Papers.arxiv_2305_17585
open Finset
open scoped Function

section BaseDecomp

/-- Every natural number `m` decomposes as `m.divMaxPow b * b ^ multiplicity b m`. -/
theorem eq_divMaxPow_mul_pow (b m : ℕ) :
    m = m.divMaxPow b * b ^ multiplicity b m := by
  rw [← Nat.padicValNat_def, Nat.divMaxPow_mul_pow_padicValNat]

/-- For `1 ≤ m`, the `b`-free quotient `m.divMaxPow b` is strictly positive. -/
theorem divMaxPow_pos {b m : ℕ} (hm : 1 ≤ m) : 0 < m.divMaxPow b := by
  by_contra hle
  have hz : m.divMaxPow b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hle)
  have heq := eq_divMaxPow_mul_pow b m
  rw [hz, zero_mul] at heq
  omega

/-- For `2 ≤ b` and `1 ≤ m`, `b` does not divide `m.divMaxPow b`. -/
theorem not_dvd_divMaxPow {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ¬ b ∣ m.divMaxPow b :=
  Nat.not_dvd_divMaxPow (by omega) (by omega)

/-- Uniqueness of the exponent in `m = n * b ^ j` when `2 ≤ b`, `1 ≤ m`, and `b ∤ n`. -/
theorem multiplicity_eq_of_eq_mul_pow {b m n j : ℕ} (hm : 1 ≤ m)
    (heq : m = n * b ^ j) (hndvd : ¬ b ∣ n) : multiplicity b m = j := by
  have hmax := Nat.maxPowDvdDiv_of_pow_mul_eq (p := b) (n := m) (k := j) (l := n)
    (by omega) (by rw [mul_comm, heq]) hndvd
  have hfst := congrArg Prod.fst hmax
  rwa [Nat.fst_maxPowDvdDiv] at hfst

/-- Uniqueness of the `b`-free quotient in `m = n * b ^ j` when `2 ≤ b`, `1 ≤ m`, and `b ∤ n`. -/
theorem divMaxPow_eq_of_eq_mul_pow {b m n j : ℕ} (hm : 1 ≤ m)
    (heq : m = n * b ^ j) (hndvd : ¬ b ∣ n) : m.divMaxPow b = n := by
  have hmax := Nat.maxPowDvdDiv_of_pow_mul_eq (p := b) (n := m) (k := j) (l := n)
    (by omega) (by rw [mul_comm, heq]) hndvd
  have hsnd := congrArg Prod.snd hmax
  rwa [Nat.snd_maxPowDvdDiv] at hsnd

/-- Shifting `m ≥ 1` by `b ^ j` (`2 ≤ b`) adds `j` to its base-`b` valuation. -/
theorem multiplicity_mul_pow {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (j : ℕ) :
    multiplicity b (m * b ^ j) = multiplicity b m + j := by
  rw [mul_comm]
  exact multiplicity_base_pow_mul (by omega) (by omega) j

/-- Multiplying `m` by `b ^ j` (`2 ≤ b`) preserves its `b`-free quotient `m.divMaxPow b`. -/
theorem divMaxPow_mul_pow {b : ℕ} (hb : 2 ≤ b) (m j : ℕ) :
    (m * b ^ j).divMaxPow b = m.divMaxPow b := by
  rw [mul_comm]
  exact Nat.divMaxPow_base_pow_mul (by omega) m j

end BaseDecomp

section CanonicalBijections

private lemma mul_succ_sub_pos {b r n : ℕ} (hr2 : r < b) :
    1 ≤ b * (n + 1) - r := by
  have hle : r + 1 ≤ b * (n + 1) := by
    calc
      r + 1 ≤ b := hr2
      _ ≤ b * (n + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos n)
  omega

private lemma mul_succ_sub_div {b r n : ℕ} (hr1 : 1 ≤ r) (hr2 : r < b) :
    (b * (n + 1) - r) / b = n ∧ (b * (n + 1) - r) % b = b - r := by
  have hsplit : b * (n + 1) - r = b - r + b * n := by
    rw [Nat.mul_succ, Nat.add_sub_assoc (Nat.le_of_lt hr2), Nat.add_comm (b * n)]
  have hlt : b - r < b := Nat.sub_lt (by omega) hr1
  rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_add]
  exact ⟨rfl, rfl⟩

private lemma not_dvd_mul_succ_sub {b r n : ℕ} (hr1 : 1 ≤ r) (hr2 : r < b) :
    ¬ b ∣ b * (n + 1) - r := by
  intro hdvd
  have hmod : (b * (n + 1) - r) % b = b - r := (mul_succ_sub_div (n := n) hr1 hr2).2
  rw [Nat.dvd_iff_mod_eq_zero] at hdvd
  omega

private lemma factor_mul_pow_pos {b r n j : ℕ} (hb : 2 ≤ b) (hr2 : r < b) :
    1 ≤ (b * (n + 1) - r) * b ^ j :=
  Nat.mul_pos (mul_succ_sub_pos hr2) (Nat.pow_pos (by omega))

private lemma mod_pos_of_not_dvd {b q : ℕ} (hb : 2 ≤ b) (hndvd : ¬ b ∣ q) :
    1 ≤ q % b ∧ q % b < b := by
  have hmod_ne : q % b ≠ 0 := fun hmod ↦ hndvd (Nat.dvd_of_mod_eq_zero hmod)
  exact ⟨Nat.pos_of_ne_zero hmod_ne, Nat.mod_lt q (by omega)⟩

/-- Canonical bijection between `ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ` and `{m : ℕ // 1 ≤ m}` for any
integer base `b ≥ 2`, sending `(j, r, n)` to `(b * (n + 1) - r) * b ^ j`. -/
noncomputable def baseFactorEquiv (b : ℕ) (hb : 2 ≤ b) :
    ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ≃ {m : ℕ // 1 ≤ m} where
  toFun p := ⟨(b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1, by
    exact Nat.mul_pos (by
      have hr : p.2.1.1 + 1 ≤ b * (p.2.2 + 1) :=
        p.2.1.2.2.trans_le (Nat.le_mul_of_pos_right b (Nat.succ_pos _))
      omega) (Nat.pow_pos (by omega))⟩
  invFun m :=
    let j := multiplicity b m.1
    let q := m.1.divMaxPow b
    have hq_mod : 1 ≤ q % b ∧ q % b < b := by
      have hndvd : ¬ b ∣ q := Nat.not_dvd_divMaxPow (by omega) (by omega)
      exact ⟨Nat.pos_of_ne_zero fun hm ↦ hndvd (Nat.dvd_of_mod_eq_zero hm), Nat.mod_lt q (by omega)⟩
    ⟨j, ⟨b - q % b, ⟨Nat.sub_pos_of_lt hq_mod.2, Nat.sub_lt (by omega) hq_mod.1⟩⟩, q / b⟩
  left_inv p := by
    rcases p with ⟨j, ⟨r, hr1, hr2⟩, n⟩
    have hm_pos : 1 ≤ (b * (n + 1) - r) * b ^ j := factor_mul_pow_pos hb hr2
    have hndvd : ¬ b ∣ b * (n + 1) - r := not_dvd_mul_succ_sub hr1 hr2
    have hj : multiplicity b ((b * (n + 1) - r) * b ^ j) = j :=
      multiplicity_eq_of_eq_mul_pow hm_pos rfl hndvd
    have hq : ((b * (n + 1) - r) * b ^ j).divMaxPow b = b * (n + 1) - r :=
      divMaxPow_eq_of_eq_mul_pow hm_pos rfl hndvd
    have hdivmod := mul_succ_sub_div (n := n) hr1 hr2
    apply Prod.ext
    · exact hj
    · apply Prod.ext
      · apply Subtype.ext
        dsimp only
        rw [hq, hdivmod.2]
        omega
      · dsimp only
        rw [hq, hdivmod.1]
  right_inv m := by
    apply Subtype.ext
    dsimp only
    have hndvd := not_dvd_divMaxPow hb m.2
    have hq_mod := mod_pos_of_not_dvd hb hndvd
    have heuc : m.1.divMaxPow b = b * (m.1.divMaxPow b / b) + m.1.divMaxPow b % b := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod (m.1.divMaxPow b) b).symm
    have hsub : b * (m.1.divMaxPow b / b + 1) - (b - m.1.divMaxPow b % b) =
        m.1.divMaxPow b := by
      have hle : m.1.divMaxPow b % b ≤ b := Nat.le_of_lt hq_mod.2
      calc
        b * (m.1.divMaxPow b / b + 1) - (b - m.1.divMaxPow b % b)
            = b * (m.1.divMaxPow b / b) + b - (b - m.1.divMaxPow b % b) := by
              rw [Nat.mul_succ]
        _ = b * (m.1.divMaxPow b / b) + (b - (b - m.1.divMaxPow b % b)) := by
              rw [Nat.add_sub_assoc (Nat.sub_le b _)]
        _ = b * (m.1.divMaxPow b / b) + m.1.divMaxPow b % b := by
              rw [Nat.sub_sub_self hle]
        _ = m.1.divMaxPow b := heuc.symm
    rw [hsub]
    exact (eq_divMaxPow_mul_pow b m.1).symm

/-- Forward evaluation formula for `baseFactorEquiv`. -/
@[simp, grind =]
theorem baseFactorEquiv_apply (b : ℕ) (hb : 2 ≤ b)
    (p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ) :
    (baseFactorEquiv b hb p).1 = (b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1 :=
  rfl

/-- The first coordinate of `(baseFactorEquiv b hb).symm m` is `multiplicity b m.1`. -/
@[simp, grind =]
theorem baseFactorEquiv_symm_apply_fst (b : ℕ) (hb : 2 ≤ b) (m : {m : ℕ // 1 ≤ m}) :
    ((baseFactorEquiv b hb).symm m).1 = multiplicity b m.1 :=
  rfl

/-- Explicit formulas for the second and third coordinates of `(baseFactorEquiv b hb).symm m`. -/
@[simp]
theorem baseFactorEquiv_symm_apply (b : ℕ) (hb : 2 ≤ b) (m : {m : ℕ // 1 ≤ m}) :
    ((baseFactorEquiv b hb).symm m).2.1.1 = b - m.1.divMaxPow b % b ∧
      ((baseFactorEquiv b hb).symm m).2.2 = m.1.divMaxPow b / b :=
  ⟨rfl, rfl⟩

/-- Evaluating the base-`b` valuation of `baseFactorEquiv b hb p` recovers `p.1`. -/
theorem multiplicity_baseFactorEquiv (b : ℕ) (hb : 2 ≤ b)
    (p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ) :
    multiplicity b (baseFactorEquiv b hb p).1 = p.1 := by
  rw [← baseFactorEquiv_symm_apply_fst b hb (baseFactorEquiv b hb p), Equiv.symm_apply_apply]

private lemma lt_multiplicity_base_mul {b n j : ℕ} (hb : 2 ≤ b) :
    j < multiplicity b (b * (n + 1) * b ^ j) := by
  have hm_pos : 1 ≤ b * (n + 1) * b ^ j :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos n)) (Nat.pow_pos (by omega))
  have hdvd : b ^ (j + 1) ∣ b * (n + 1) * b ^ j := by
    refine ⟨n + 1, ?_⟩
    rw [pow_succ']
    ring
  have hle : j + 1 ≤ multiplicity b (b * (n + 1) * b ^ j) :=
    (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mp hdvd
  exact Nat.lt_of_succ_le hle

private lemma mul_pow_succ_dvd_of_lt_multiplicity {b m k : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hk : k < multiplicity b m) : b * b ^ k ∣ m := by
  have hle : k + 1 ≤ multiplicity b m := Nat.succ_le_of_lt hk
  have hdvd : b ^ (k + 1) ∣ m := (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mpr hle
  rwa [pow_succ'] at hdvd

/-- Canonical bijection between `ℕ × ℕ` and the valuation bundle
`Σ m : {m : ℕ // 1 ≤ m}, Fin (multiplicity b m.1)`, mapping `(j, n)` to
`(b * (n + 1) * b ^ j, j)`. -/
noncomputable def baseMulEquiv (b : ℕ) (hb : 2 ≤ b) :
    ℕ × ℕ ≃ Σ m : {m : ℕ // 1 ≤ m}, Fin (multiplicity b m.1) where
  toFun p :=
    ⟨⟨b * (p.2 + 1) * b ^ p.1,
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos p.2)) (Nat.pow_pos (by omega))⟩,
     ⟨p.1, by
       have hdvd : b ^ (p.1 + 1) ∣ b * (p.2 + 1) * b ^ p.1 := by
         refine ⟨p.2 + 1, ?_⟩
         rw [pow_succ']
         ring
       exact Nat.lt_of_succ_le
         ((Nat.pow_dvd_iff_le_multiplicity (by omega) (by positivity)).mp hdvd)⟩⟩
  invFun q :=
    ⟨q.2.1, q.1.1 / (b * b ^ q.2.1) - 1⟩
  left_inv p := by
    rcases p with ⟨j, n⟩
    have hden_pos : 0 < b * b ^ j := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hmul : b * (n + 1) * b ^ j = (n + 1) * (b * b ^ j) := by ring
    apply Prod.ext
    · rfl
    · dsimp only
      rw [hmul, Nat.mul_div_cancel _ hden_pos]
      omega
  right_inv q := by
    rcases q with ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    have hdvd := mul_pow_succ_dvd_of_lt_multiplicity hb hm hk
    have hden_pos : 0 < b * b ^ k := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hq_pos : 1 ≤ m / (b * b ^ k) := Nat.div_pos (Nat.le_of_dvd hm hdvd) hden_pos
    have hmul : b * (m / (b * b ^ k) - 1 + 1) * b ^ k = m / (b * b ^ k) * (b * b ^ k) := by
      have hsub : m / (b * b ^ k) - 1 + 1 = m / (b * b ^ k) := Nat.sub_add_cancel hq_pos
      rw [hsub]
      ring
    have heq : b * (m / (b * b ^ k) - 1 + 1) * b ^ k = m := by
      rw [hmul, Nat.div_mul_cancel hdvd]
    apply Sigma.ext
    · exact Subtype.ext heq
    · exact (Fin.heq_ext_iff (congrArg (multiplicity b) heq)).mpr rfl

/-- Forward evaluation formula for `baseMulEquiv`. -/
@[simp]
theorem baseMulEquiv_apply (b : ℕ) (hb : 2 ≤ b) (p : ℕ × ℕ) :
    (baseMulEquiv b hb p).1.1 = b * (p.2 + 1) * b ^ p.1 ∧
      (baseMulEquiv b hb p).2.1 = p.1 :=
  ⟨rfl, rfl⟩

/-- Inverse evaluation formula for `baseMulEquiv`. -/
@[simp]
theorem baseMulEquiv_symm_apply (b : ℕ) (hb : 2 ≤ b)
    (q : Σ m : {m : ℕ // 1 ≤ m}, Fin (multiplicity b m.1)) :
    (baseMulEquiv b hb).symm q = (q.2.1, q.1.1 / (b * b ^ q.2.1) - 1) :=
  rfl

/-- Shifted bijection between `{j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ` and
`{p : ℕ // 1 ≤ p}` sending `(j, r, n)` to `(b * (n + 1) - r) * b ^ (j - J)`. -/
noncomputable def baseTruncFactorEquiv (b : ℕ) (hb : 2 ≤ b) (J : ℕ) :
    {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ≃ {p : ℕ // 1 ≤ p} :=
  let shiftEquiv : {j : ℕ // J ≤ j} ≃ ℕ :=
    { toFun := fun j ↦ j.1 - J
      invFun := fun k ↦ ⟨k + J, Nat.le_add_left J k⟩
      left_inv := fun j ↦ Subtype.ext (Nat.sub_add_cancel j.2)
      right_inv := fun k ↦ Nat.add_sub_cancel k J }
  (Equiv.prodCongr shiftEquiv (Equiv.refl _)).trans (baseFactorEquiv b hb)

/-- Forward evaluation formula for `baseTruncFactorEquiv`. -/
@[simp]
theorem baseTruncFactorEquiv_apply (b : ℕ) (hb : 2 ≤ b) (J : ℕ)
    (t : {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ) :
    (baseTruncFactorEquiv b hb J t).1 = (b * (t.2.2 + 1) - t.2.1.1) * b ^ (t.1.1 - J) :=
  rfl

/-- Inverse evaluation formula for `baseTruncFactorEquiv` first coordinate. -/
@[simp]
theorem baseTruncFactorEquiv_symm_apply (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (p : {p : ℕ // 1 ≤ p}) :
    ((baseTruncFactorEquiv b hb J).symm p).1.1 = multiplicity b p.1 + J :=
  rfl

/-- Multiplying `(baseTruncFactorEquiv b hb J t).1` by `b ^ J` recovers the unshifted index
`(b * (t.2.2 + 1) - t.2.1.1) * b ^ t.1.1`. -/
theorem baseTruncFactorEquiv_mul_pow (b : ℕ) (hb : 2 ≤ b) (J : ℕ)
    (t : {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ) :
    (baseTruncFactorEquiv b hb J t).1 * b ^ J = (b * (t.2.2 + 1) - t.2.1.1) * b ^ t.1.1 := by
  rw [baseTruncFactorEquiv_apply, mul_assoc, ← pow_add, Nat.sub_add_cancel t.1.2]

/-- The base-`b` valuation of `(baseTruncFactorEquiv b hb J t).1 * b ^ J` equals both
`J + multiplicity b (baseTruncFactorEquiv b hb J t).1` and `t.1.1`. -/
theorem multiplicity_baseTruncFactorEquiv_mul_pow (b : ℕ) (hb : 2 ≤ b) (J : ℕ)
    (t : {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ) :
    multiplicity b ((baseTruncFactorEquiv b hb J t).1 * b ^ J) =
        J + multiplicity b (baseTruncFactorEquiv b hb J t).1 ∧
      J + multiplicity b (baseTruncFactorEquiv b hb J t).1 = t.1.1 := by
  have hp := (baseTruncFactorEquiv b hb J t).2
  have h1 : multiplicity b ((baseTruncFactorEquiv b hb J t).1 * b ^ J) =
      J + multiplicity b (baseTruncFactorEquiv b hb J t).1 := by
    rw [multiplicity_mul_pow hb hp J, add_comm]
  have hndvd : ¬ b ∣ b * (t.2.2 + 1) - t.2.1.1 :=
    not_dvd_mul_succ_sub (n := t.2.2) t.2.1.2.1 t.2.1.2.2
  have h2 : multiplicity b (baseTruncFactorEquiv b hb J t).1 = t.1.1 - J := by
    rw [baseTruncFactorEquiv_apply]
    exact multiplicity_eq_of_eq_mul_pow (baseTruncFactorEquiv_apply b hb J t ▸ hp) rfl hndvd
  refine ⟨h1, ?_⟩
  rw [h2, add_comm, Nat.sub_add_cancel t.1.2]

end CanonicalBijections

section ValuationPartition

/-- The set of positive integers with base-`b` valuation equal to `j`. -/
def valuationPartitionSet (b j : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ multiplicity b m = j}

/-- Explicit unfolding lemma for `valuationPartitionSet`. -/
theorem valuationPartitionSet_def (b j : ℕ) :
    valuationPartitionSet b j = {m : ℕ | 1 ≤ m ∧ multiplicity b m = j} :=
  rfl

/-- Membership characterization for `valuationPartitionSet`. -/
@[simp, grind =]
theorem mem_valuationPartitionSet_iff (b j m : ℕ) :
    m ∈ valuationPartitionSet b j ↔ 1 ≤ m ∧ multiplicity b m = j :=
  Iff.rfl

/-- For `2 ≤ b`, `valuationPartitionSet b j` equals the image of
`(r, n) ↦ (b * (n + 1) - r) * b ^ j` over `1 ≤ r < b` and `n : ℕ`. -/
theorem valuationPartitionSet_eq_image {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    valuationPartitionSet b j =
      {m : ℕ | ∃ r n, 1 ≤ r ∧ r < b ∧ m = (b * (n + 1) - r) * b ^ j} := by
  ext m
  simp only [mem_valuationPartitionSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hm, hval⟩
    let p := (baseFactorEquiv b hb).symm ⟨m, hm⟩
    have hp_val : p.1 = j := by
      simpa [p, baseFactorEquiv_symm_apply_fst] using hval
    refine ⟨p.2.1.1, p.2.2, p.2.1.2.1, p.2.1.2.2, ?_⟩
    have heq := congrArg Subtype.val ((baseFactorEquiv b hb).apply_symm_apply ⟨m, hm⟩)
    rw [baseFactorEquiv_apply, hp_val] at heq
    exact heq.symm
  · rintro ⟨r, n, hr1, hr2, rfl⟩
    have hm_pos : 1 ≤ (b * (n + 1) - r) * b ^ j := factor_mul_pow_pos hb hr2
    refine ⟨hm_pos, ?_⟩
    exact multiplicity_eq_of_eq_mul_pow hm_pos rfl (not_dvd_mul_succ_sub hr1 hr2)

/-- The valuation partition sets `valuationPartitionSet b j` are pairwise disjoint in `j`. -/
theorem pairwise_disjoint_valuationPartitionSet (b : ℕ) :
    Pairwise (Disjoint on valuationPartitionSet b) := by
  intro j₁ j₂ hne
  rw [Function.onFun_apply, Set.disjoint_left]
  intro m hm₁ hm₂
  rw [mem_valuationPartitionSet_iff] at hm₁ hm₂
  exact hne (hm₁.2.symm.trans hm₂.2)

/-- The union of `valuationPartitionSet b j` over all `j : ℕ` is `{m : ℕ | 1 ≤ m}`. -/
theorem iUnion_valuationPartitionSet (b : ℕ) :
    (⋃ j : ℕ, valuationPartitionSet b j) = {m : ℕ | 1 ≤ m} := by
  ext m
  simp only [Set.mem_iUnion, mem_valuationPartitionSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hm, _⟩ ↦ hm, fun hm ↦ ⟨multiplicity b m, hm, rfl⟩⟩

end ValuationPartition

section MultisetDuality

/-- Finite-cutoff multiset `C_b^{\le N}` collecting `(b * (n + 1) - r) * b ^ j ≤ N` over
`0 ≤ j ≤ N`, `1 ≤ r < b`, `0 ≤ n ≤ N`. -/
def multisetC (b N : ℕ) : Multiset ℕ :=
  (((Finset.range (N + 1) ×ˢ Finset.Ico 1 b ×ˢ Finset.range (N + 1)).val).map
    fun p ↦ (b * (p.2.2 + 1) - p.2.1) * b ^ p.1).filter (· ≤ N)

/-- Explicit unfolding lemma for `multisetC`. -/
theorem multisetC_def (b N : ℕ) :
    multisetC b N =
      (((Finset.range (N + 1) ×ˢ Finset.Ico 1 b ×ˢ Finset.range (N + 1)).val).map
        fun p ↦ (b * (p.2.2 + 1) - p.2.1) * b ^ p.1).filter (· ≤ N) :=
  rfl

/-- Finite-cutoff multiset `D_b^{\le N}` collecting `b * (n + 1) * b ^ j ≤ N` over
`0 ≤ j ≤ N`, `0 ≤ n ≤ N`. -/
def multisetD (b N : ℕ) : Multiset ℕ :=
  (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).val).map
    fun p ↦ b * (p.2 + 1) * b ^ p.1).filter (· ≤ N)

/-- Explicit unfolding lemma for `multisetD`. -/
theorem multisetD_def (b N : ℕ) :
    multisetD b N =
      (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).val).map
        fun p ↦ b * (p.2 + 1) * b ^ p.1).filter (· ≤ N) :=
  rfl

/-- Finite-cutoff multiset `E_b^{\le N}` repeating each `m ∈ [1, N]` with multiplicity
`multiplicity b m`. -/
noncomputable def multisetE (b N : ℕ) : Multiset ℕ :=
  (Finset.Icc 1 N).val.bind fun m ↦ Multiset.replicate (multiplicity b m) m

/-- Explicit unfolding lemma for `multisetE`. -/
theorem multisetE_def (b N : ℕ) :
    multisetE b N =
      (Finset.Icc 1 N).val.bind fun m ↦ Multiset.replicate (multiplicity b m) m :=
  rfl

private lemma count_map_finset_eq_card {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (y : β) :
    Multiset.count y (s.val.map f) = #{x ∈ s | f x = y} := by
  classical
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 2
  ext x
  exact eq_comm

/-- Multiplicity of `m` in `multisetC b N` for `2 ≤ b`: `1` if `1 ≤ m ≤ N`, and `0` otherwise. -/
theorem count_multisetC {b : ℕ} (hb : 2 ≤ b) (N m : ℕ) :
    Multiset.count m (multisetC b N) = if 1 ≤ m ∧ m ≤ N then 1 else 0 := by
  classical
  rw [multisetC_def, Multiset.count_filter]
  split_ifs with hmN hm1
  · rw [count_map_finset_eq_card]
    have hm_pos : 1 ≤ m := hm1.1
    let p := (baseFactorEquiv b hb).symm ⟨m, hm_pos⟩
    have hp_eq : (b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1 = m := by
      rw [← baseFactorEquiv_apply b hb p]
      exact congrArg Subtype.val ((baseFactorEquiv b hb).apply_symm_apply ⟨m, hm_pos⟩)
    have hp_mem : (p.1, p.2.1.1, p.2.2) ∈
        (Finset.range (N + 1) ×ˢ Finset.Ico 1 b ×ˢ Finset.range (N + 1)).filter
          fun q ↦ (b * (q.2.2 + 1) - q.2.1) * b ^ q.1 = m := by
      have hpow_le : b ^ p.1 ≤ m := by
        rw [← hp_eq]
        exact Nat.le_mul_of_pos_left _ (mul_succ_sub_pos p.2.1.2.2)
      have hj_lt : p.1 < N + 1 := by
        calc
          p.1 < 2 ^ p.1 := Nat.lt_two_pow_self
          _ ≤ b ^ p.1 := Nat.pow_le_pow_left hb p.1
          _ ≤ m := hpow_le
          _ < N + 1 := Nat.lt_succ_of_le hmN
      have hmul_le : b * (p.2.2 + 1) - p.2.1.1 ≤ m := by
        rw [← hp_eq]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have hn_lt : p.2.2 < N + 1 := by
        have hbp : 2 * p.2.2 ≤ b * p.2.2 := Nat.mul_le_mul_right p.2.2 hb
        have hr_lt : p.2.1.1 < b := p.2.1.2.2
        have hsucc : b * (p.2.2 + 1) = b * p.2.2 + b := Nat.mul_succ b p.2.2
        omega
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      exact ⟨⟨hj_lt, ⟨p.2.1.2.1, p.2.1.2.2⟩, hn_lt⟩, hp_eq⟩
    refine Finset.card_eq_one.mpr ⟨(p.1, p.2.1.1, p.2.2), Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hp_mem, fun q hq ↦ ?_⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hq
    let q' : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ := (q.1, ⟨q.2.1, hq.1.2.1⟩, q.2.2)
    have hq'_eq : baseFactorEquiv b hb q' = ⟨m, hm_pos⟩ :=
      Subtype.ext (by rw [baseFactorEquiv_apply]; exact hq.2)
    have hqp : q' = p := (baseFactorEquiv b hb).eq_symm_apply.mpr hq'_eq
    exact congrArg (fun x : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦ (x.1, x.2.1.1, x.2.2)) hqp
  · rw [count_map_finset_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq heq
    simp only [Finset.mem_product, Finset.mem_Ico] at hq
    have hpos := factor_mul_pow_pos hb (j := q.1) (n := q.2.2) hq.2.1.2
    omega
  · omega
  · rfl

/-- For `2 ≤ b` and any `N : ℕ`, `multisetC b N` equals the multiset of integers in `[1, N]`. -/
theorem multisetC_eq_Icc {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    multisetC b N = (Finset.Icc 1 N).val := by
  ext m
  rw [count_multisetC hb]
  by_cases hm : 1 ≤ m ∧ m ≤ N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
      Multiset.count_eq_one_of_mem (Finset.Icc 1 N).nodup]
    simpa [Finset.mem_Icc] using hm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    exact (Multiset.count_eq_zero.mpr (by simpa [Finset.mem_val, Finset.mem_Icc] using hm)).symm

/-- Multiplicity of `m` in `multisetD b N` for `2 ≤ b`: `multiplicity b m` if `1 ≤ m ≤ N`,
and `0` otherwise. -/
theorem count_multisetD {b : ℕ} (hb : 2 ≤ b) (N m : ℕ) :
    Multiset.count m (multisetD b N) = if 1 ≤ m ∧ m ≤ N then multiplicity b m else 0 := by
  classical
  rw [multisetD_def, Multiset.count_filter]
  split_ifs with hmN hm1
  · rw [count_map_finset_eq_card]
    have hm_pos : 1 ≤ m := hm1.1
    let f : Fin (multiplicity b m) → ℕ × ℕ :=
      fun k ↦ (baseMulEquiv b hb).symm ⟨⟨m, hm_pos⟩, k⟩
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ h
      have h' := (baseMulEquiv b hb).symm.injective h
      have hfst : k₁.1 = k₂.1 := by
        have hinj := (Sigma.mk.inj_iff.mp h').2
        exact congrArg Fin.val (eq_of_heq hinj)
      exact Fin.ext hfst
    have hf_mem : ∀ k, f k ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        fun p ↦ b * (p.2 + 1) * b ^ p.1 = m := by
      intro k
      have hq := congrArg (fun x ↦ x.1.1)
        ((baseMulEquiv b hb).apply_symm_apply ⟨⟨m, hm_pos⟩, k⟩)
      simp only [baseMulEquiv_apply] at hq
      have hj_lt : (f k).1 < N + 1 := by
        have hpow : b ^ ((f k).1 + 1) ≤ m := by
          rw [← hq, pow_succ']
          calc
            b * b ^ (f k).1 ≤ b * (b ^ (f k).1 * ((f k).2 + 1)) :=
              Nat.mul_le_mul_left b (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
            _ = b * ((f k).2 + 1) * b ^ (f k).1 := by ring
        calc
          (f k).1 < (f k).1 + 1 := Nat.lt_succ_self _
          _ < 2 ^ ((f k).1 + 1) := Nat.lt_two_pow_self
          _ ≤ b ^ ((f k).1 + 1) := Nat.pow_le_pow_left hb _
          _ ≤ m := hpow
          _ < N + 1 := Nat.lt_succ_of_le hmN
      have hn_lt : (f k).2 < N + 1 := by
        have hn_le : (f k).2 + 1 ≤ m := by
          rw [← hq]
          calc
            (f k).2 + 1 ≤ b * ((f k).2 + 1) := Nat.le_mul_of_pos_left _ (by omega)
            _ ≤ b * ((f k).2 + 1) * b ^ (f k).1 :=
              Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        omega
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hj_lt, hn_lt⟩, hq⟩
    have hcard_eq : #{p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1) |
        b * (p.2 + 1) * b ^ p.1 = m} = Fintype.card (Fin (multiplicity b m)) := by
      rw [Fintype.card_fin]
      refine Finset.card_eq_of_bijective (fun i hi ↦ f ⟨i, hi⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have hlt : p.1 < multiplicity b m := by
          simpa only [hp.2] using lt_multiplicity_base_mul (n := p.2) (j := p.1) hb
        have hq : baseMulEquiv b hb p = ⟨⟨m, hm_pos⟩, ⟨p.1, hlt⟩⟩ := by
          apply Sigma.ext (Subtype.ext hp.2)
          exact (Fin.heq_ext_iff (congrArg (multiplicity b) hp.2)).mpr rfl
        exact ⟨p.1, hlt, ((baseMulEquiv b hb).eq_symm_apply.mpr hq).symm⟩
      · intro i hi
        exact hf_mem ⟨i, hi⟩
      · intro i j hi hj hij
        exact congrArg Fin.val (hf_inj hij)
    simpa using hcard_eq
  · rw [count_map_finset_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ heq
    have hpos : 1 ≤ b * (p.2 + 1) * b ^ p.1 :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos p.2)) (Nat.pow_pos (by omega))
    omega
  · omega
  · rfl

/-- Multiplicity of `m` in `multisetE b N`: `multiplicity b m` if `1 ≤ m ≤ N`, and `0`
otherwise. -/
theorem count_multisetE (b N m : ℕ) :
    Multiset.count m (multisetE b N) = if 1 ≤ m ∧ m ≤ N then multiplicity b m else 0 := by
  classical
  rw [multisetE_def, Multiset.count_bind]
  have hsum : (Finset.Icc 1 N).sum
      (fun x ↦ Multiset.count m (Multiset.replicate (multiplicity b x) x)) =
      if 1 ≤ m ∧ m ≤ N then multiplicity b m else 0 := by
    simp only [Multiset.count_replicate]
    rw [Finset.sum_ite_eq']
    by_cases hm : 1 ≤ m ∧ m ≤ N
    · simp [Finset.mem_Icc, hm]
    · simp [Finset.mem_Icc, hm]
  simpa [Finset.sum_val] using hsum

/-- Finite-cutoff multiset duality: `multisetD b N = multisetE b N` for every `2 ≤ b` and
`N : ℕ`. -/
theorem multisetD_eq_multisetE {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    multisetD b N = multisetE b N := by
  ext m
  rw [count_multisetD hb, count_multisetE]

/-- For `2 ≤ b` and `1 ≤ m`, the fiber of `(j, r, n) ↦ (b * (n + 1) - r) * b ^ j` over `m` has
cardinality `1`. -/
theorem card_baseFactorFiber {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    Nat.card {p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ //
      (b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1 = m} = 1 := by
  have heq : {p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ //
      (b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1 = m} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨(baseFactorEquiv b hb).symm ⟨m, hm⟩, by
        rw [← baseFactorEquiv_apply b hb ((baseFactorEquiv b hb).symm ⟨m, hm⟩)]
        exact congrArg Subtype.val ((baseFactorEquiv b hb).apply_symm_apply ⟨m, hm⟩)⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        exact (baseFactorEquiv b hb).symm_apply_eq.mpr
          (Subtype.ext (by rw [baseFactorEquiv_apply]; exact p.2.symm))
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_unique]

/-- For `2 ≤ b` and every `m : ℕ`, the fiber `{(j, n) : ℕ × ℕ // b * (n + 1) * b ^ j = m}` has
cardinality `multiplicity b m`. -/
theorem card_baseMulFiber {b m : ℕ} (hb : 2 ≤ b) :
    Nat.card {p : ℕ × ℕ // b * (p.2 + 1) * b ^ p.1 = m} = multiplicity b m := by
  by_cases hm : 1 ≤ m
  · have heq : {p : ℕ × ℕ // b * (p.2 + 1) * b ^ p.1 = m} ≃ Fin (multiplicity b m) :=
      { toFun := fun p ↦ ⟨p.1.1, by
          simpa only [p.2] using lt_multiplicity_base_mul (n := p.1.2) (j := p.1.1) hb⟩
        invFun := fun k ↦ ⟨(baseMulEquiv b hb).symm ⟨⟨m, hm⟩, k⟩, by
          simpa [baseMulEquiv_apply] using
            congrArg (fun x ↦ x.1.1) ((baseMulEquiv b hb).apply_symm_apply ⟨⟨m, hm⟩, k⟩)⟩
        left_inv := fun p ↦ by
          apply Subtype.ext
          have hlt : p.1.1 < multiplicity b m := by
            simpa only [p.2] using lt_multiplicity_base_mul (n := p.1.2) (j := p.1.1) hb
          have hp : baseMulEquiv b hb p.1 = ⟨⟨m, hm⟩, ⟨p.1.1, hlt⟩⟩ := by
            apply Sigma.ext (Subtype.ext p.2)
            exact (Fin.heq_ext_iff (congrArg (multiplicity b) p.2)).mpr rfl
          exact ((baseMulEquiv b hb).eq_symm_apply.mpr hp).symm
        right_inv := fun k ↦ by
          apply Fin.ext
          rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hm0 : m = 0 := by omega
    subst hm0
    have hempty : IsEmpty {p : ℕ × ℕ // b * (p.2 + 1) * b ^ p.1 = 0} :=
      ⟨fun p ↦ by
        have hpos : 0 < b * (p.1.2 + 1) * b ^ p.1.1 :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.pow_pos (by omega))
        omega⟩
    rw [Nat.card_of_isEmpty, multiplicity_zero_right]

end MultisetDuality

end Papers.arxiv_2305_17585
