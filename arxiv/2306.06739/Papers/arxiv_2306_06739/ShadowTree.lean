module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Nir Drucker, Eyal Kushnir,
   Ramy Masalha, Hayim Shaul, "Generating One-Hot Maps under Encryption", arXiv:2306.06739,
   https://arxiv.org/abs/2306.06739, DOI: https://doi.org/10.1007/978-3-031-34671-2_8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06739.TreeLagrange
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A: Computing the `S[c]` Shadow Tree

This module formalizes Appendix A (`sec:sc`, `main.tex:717-842`) and the shadow-tree stabilization
of Algorithms 1 and 2 (`main.tex:567`) from Aharoni, Drucker, Kushnir, Masalha, and Shaul,
*Generating One-Hot Maps under Encryption* (`arXiv:2306.06739`):

* **Exact factorial closed form for `S[c]` (`main.tex:723-729`)**:
  `lagrangeDenom n c = (-1)^(n - 1 - c) * c! * (n - 1 - c)!` and its reciprocal `lagrangeWeight`,
  matching the nonzero integer interval `{c - (n - 1), …, c} \ {0}`.
* **Observation 1 (`obs:sc1`, `main.tex:733-735`)**:
  Proves a compiling counterexample to the literal statement ("when `c` is odd `S[c] < 0`
  otherwise `S[c] > 0`") at the paper's own `n = 8` example (`c = 0` is even yet `S[0] = -1/5040 <
  0`, and `c = 1` is odd yet `S[1] = 1/720 > 0`), and proves the sharp repaired characterization
  `S[c] < 0 ↔ Odd (n - 1 - c)` (which reduces to `Odd c` for odd `n` and `Even c` for even `n`,
  including all `n = 2 ^ d` with `d ≥ 1`).
* **Observation 2 (`obs:sc2`, `main.tex:737-739`)**:
  Proves a compiling counterexample to the literal statement `S[c] = -S[n - c]` (shifted index at
  `n = 8, c = 1` and sign flip at odd `n = 3, c = 1`), and proves the sharp repaired identity
  `S[c] = (-1)^(n - 1) * S[n - 1 - c]` (so `S[c] = -S[n - 1 - c]` for all even `n = 2 ^ d`).
* **Algorithm 3 (`alg:calcsc`, `main.tex:753-793`)**:
  Formalizes all three phases: bottom-up intersection tree `phase1S`/`phase1T` (proving the exact
  closed form, emptiness at the root `phase1S d d 0 = ∅`, and exact telescoping factorization along
  every leaf-to-root path), sibling swap `phase2T` (with a counterexample showing that the literal
  adjacent swap `(i, i + 1)` on `main.tex:776` fails at `d = 2`), and top-down ratio inversion
  `shadowMultiplier` (noting `l` runs down to `1`, not `0`, as in `main.tex:780`).
* **Shadow-Tree Algorithms 1 and 2 (`main.tex:567, 795-821`)**:
  Defines the scaled tree `shadowTree1Val`, proves the exact scaling invariant
  `shadowTree1Val d x v = tree1Val d x v * shadowTargetScale`, proves both `shadowAlg1Eval` and
  `shadowAlg2Eval` equal `lagrangePoly` (and hence `oneHot a` at `x = a`) **without** any final
  multiplication by `S[c]⁻¹`, and realizes `shadowAlg1Eval` as an explicit
  `Cslib.Circuits.Circuit` satisfying exact homomorphic decryption under any `ExactHE`.
* **Figures 3–4 and Table 1 (`main.tex:741-842`)**:
  Mechanically verifies every node of Figure 3 (`n = 8` Phase 1), every node of Figure 4 (`n = 8`
  shadow multipliers, noting the unswapped rightmost leaf pair in `main.tex:804`), and the exact
  rational min/max positive bounds in Table 1 for `log n = 2, 3, 4`.
-/

public section

namespace Papers.arxiv_2306_06739

open Cslib.Circuits

/-! ### Section A.1: Lagrange weights, factorial closed form, and Observations 1 & 2 -/

/-- The inverted Lagrange denominator `S[c] = (∏_{i ≠ c} (c - i))⁻¹` used throughout Appendix A
(`main.tex:723-729`). -/
def lagrangeWeight {F : Type*} [Field F] (n : ℕ) (c : Fin n) : F :=
  (lagrangeDenom (R := F) n c)⁻¹

/-- The nonzero integer factor set `S₀[c] = {c - (n - 1), …, c} \ {0}` initialized in Steps 3–4
of Algorithm 3 (`main.tex:762`). -/
def lagrangeFactorSet (n : ℕ) (c : Fin n) : Finset ℤ :=
  (Finset.Icc ((c.val : ℤ) - ((n - 1 : ℕ) : ℤ)) (c.val : ℤ)).erase 0

/-- `0` is never a member of `lagrangeFactorSet n c`. -/
theorem zero_not_mem_lagrangeFactorSet (n : ℕ) (c : Fin n) :
    (0 : ℤ) ∉ lagrangeFactorSet n c :=
  Finset.notMem_erase 0 _

/-- `lagrangeDenom n c` equals the product of all integers in `lagrangeFactorSet n c`. -/
theorem lagrangeDenom_eq_prod_factorSet {R : Type*} [CommRing R] (n : ℕ) (c : Fin n) :
    lagrangeDenom (R := R) n c = ∏ u ∈ lagrangeFactorSet n c, (u : R) := by
  rw [lagrangeDenom_eq_prod]
  refine Finset.prod_nbij (fun i : Fin n => (c.val : ℤ) - (i.val : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    have hne : i ≠ c := Finset.ne_of_mem_erase hi
    rw [lagrangeFactorSet, Finset.mem_erase, Finset.mem_Icc]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      exact hne (Fin.ext (by omega))
    · have := i.isLt
      have := c.isLt
      omega
    · omega
  · intro i₁ _ i₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  · intro u hu
    rw [Finset.mem_coe, lagrangeFactorSet, Finset.mem_erase, Finset.mem_Icc] at hu
    rcases hu with ⟨hu0, hlo, hhi⟩
    have hc := c.isLt
    have hlt : ((c.val : ℤ) - u).toNat < n := by omega
    refine ⟨⟨((c.val : ℤ) - u).toNat, hlt⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hv : ((c.val : ℤ) - u).toNat = c.val := congrArg Fin.val heq
      omega
    · dsimp only
      omega
  · intro i _
    simp only [Int.cast_sub, Int.cast_natCast]

/-- `lagrangeWeight n c` equals the product of reciprocals over `lagrangeFactorSet n c`
(`main.tex:723-729`). -/
theorem lagrangeWeight_eq_prod_factorSet {F : Type*} [Field F] (n : ℕ) (c : Fin n) :
    lagrangeWeight (F := F) n c = ∏ u ∈ lagrangeFactorSet n c, (u : F)⁻¹ := by
  rw [lagrangeWeight, lagrangeDenom_eq_prod_factorSet, Finset.prod_inv_distrib]

private theorem prod_Icc_one_int {R : Type*} [CommRing R] (k : ℕ) :
    ∏ u ∈ Finset.Icc (1 : ℤ) (k : ℤ), (u : R) = ((Nat.factorial k : ℕ) : R) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one]
    have hempty : Finset.Icc (1 : ℤ) (0 : ℤ) = ∅ := by decide
    rw [hempty, Finset.prod_empty]
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ) =
        insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (1 : ℤ) (k : ℤ)) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (((k + 1 : ℕ) : ℤ)) ∉ Finset.Icc (1 : ℤ) (k : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.prod_insert hnotmem, ih, Nat.factorial_succ, Nat.cast_mul, Int.cast_natCast]

private theorem prod_Icc_neg_int {R : Type*} [CommRing R] (m : ℕ) :
    ∏ u ∈ Finset.Icc (-(m : ℤ)) (-1 : ℤ), (u : R) =
      (-1 : R) ^ m * ((Nat.factorial m : ℕ) : R) := by
  have hbij :
      ∏ u ∈ Finset.Icc (-(m : ℤ)) (-1 : ℤ), (u : R) =
        ∏ v ∈ Finset.Icc (1 : ℤ) (m : ℤ), (-(v : R)) := by
    refine Finset.prod_nbij (fun u : ℤ => -u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_Icc] at hu ⊢
      omega
    · intro u₁ _ u₂ _ h
      exact neg_inj.mp h
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_Icc] at hv
      refine ⟨-v, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro u _
      simp only [Int.cast_neg, neg_neg]
  rw [hbij]
  have hrewrite : ∀ v : ℤ, (-(v : R)) = (-1 : R) * (v : R) := fun v => by ring
  simp_rw [hrewrite, Finset.prod_mul_distrib, Finset.prod_const, prod_Icc_one_int]
  have hcard : (Finset.Icc (1 : ℤ) (m : ℤ)).card = m := by
    rw [Int.card_Icc]
    omega
  rw [hcard]

/-- Exact factorial closed form for `lagrangeDenom n c`:
`∏_{i ≠ c} (c - i) = (-1)^(n - 1 - c) * c! * (n - 1 - c)!`. -/
theorem lagrangeDenom_eq_factorial {R : Type*} [CommRing R] (n : ℕ) (c : Fin n) :
    lagrangeDenom (R := R) n c =
      (-1 : R) ^ (n - 1 - c.val) *
        ((Nat.factorial c.val : ℕ) : R) *
        ((Nat.factorial (n - 1 - c.val) : ℕ) : R) := by
  rw [lagrangeDenom_eq_prod_factorSet]
  have hc := c.isLt
  have hsplit : lagrangeFactorSet n c =
      Finset.Icc (-(n - 1 - c.val : ℕ) : ℤ) (-1 : ℤ) ∪ Finset.Icc (1 : ℤ) (c.val : ℤ) := by
    ext u
    simp only [lagrangeFactorSet, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (-(n - 1 - c.val : ℕ) : ℤ) (-1 : ℤ))
      (Finset.Icc (1 : ℤ) (c.val : ℤ)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.prod_union hdisj, prod_Icc_neg_int, prod_Icc_one_int]
  ring

/-- Exact factorial closed form for `lagrangeWeight n c = S[c]`. -/
theorem lagrangeWeight_eq_inv_factorial {F : Type*} [Field F] (n : ℕ) (c : Fin n) :
    lagrangeWeight (F := F) n c =
      (-1 : F) ^ (n - 1 - c.val) *
        (((Nat.factorial c.val : ℕ) : F) * ((Nat.factorial (n - 1 - c.val) : ℕ) : F))⁻¹ := by
  rw [lagrangeWeight, lagrangeDenom_eq_factorial, mul_assoc, mul_inv]
  have hpow : ((-1 : F) ^ (n - 1 - c.val))⁻¹ = (-1 : F) ^ (n - 1 - c.val) := by
    rcases Nat.even_or_odd (n - 1 - c.val) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul]
      norm_num
    · rw [hk, pow_succ, pow_mul]
      norm_num
  rw [hpow]

/-- Counterexample to the literal Observation 1 (`obs:sc1`, `main.tex:733-735`: "when `c` is odd
`S[c] < 0` otherwise `S[c] > 0`"): at the paper's own `n = 8` example (`main.tex:723-724`),
`c = 0` is even yet `S[0] = -1 / 5040 < 0`, and `c = 1` is odd yet `S[1] = 1 / 720 > 0`. -/
theorem obs_sc1_literal_false_counterexample :
    Even (0 : ℕ) ∧
      lagrangeWeight (F := ℚ) 8 ⟨0, by decide⟩ = -(1 / 5040 : ℚ) ∧
      lagrangeWeight (F := ℚ) 8 ⟨0, by decide⟩ < 0 ∧
    Odd (1 : ℕ) ∧
      lagrangeWeight (F := ℚ) 8 ⟨1, by decide⟩ = (1 / 720 : ℚ) ∧
      0 < lagrangeWeight (F := ℚ) 8 ⟨1, by decide⟩ := by
  have h0 : lagrangeWeight (F := ℚ) 8 ⟨0, by decide⟩ = -(1 / 5040 : ℚ) := by
    rw [lagrangeWeight_eq_inv_factorial]
    norm_num [Nat.factorial]
  have h1 : lagrangeWeight (F := ℚ) 8 ⟨1, by decide⟩ = (1 / 720 : ℚ) := by
    rw [lagrangeWeight_eq_inv_factorial]
    norm_num [Nat.factorial]
  refine ⟨⟨0, rfl⟩, h0, ?_, ⟨0, rfl⟩, h1, ?_⟩ <;> linarith

/-- Sharp repaired Observation 1 (negative sign): in any linearly ordered field `F`,
`S[c] < 0` if and only if `n - 1 - c` is odd. -/
theorem obs_sc1_repaired_neg {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n : ℕ) (c : Fin n) :
    lagrangeWeight (F := F) n c < 0 ↔ Odd (n - 1 - c.val) := by
  rw [lagrangeWeight_eq_inv_factorial]
  have hpos :
      0 < (((Nat.factorial c.val : ℕ) : F) * ((Nat.factorial (n - 1 - c.val) : ℕ) : F))⁻¹ := by
    apply inv_pos.mpr
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rcases Nat.even_or_odd (n - 1 - c.val) with hev | hodd
  · rw [hev.neg_one_pow, one_mul]
    constructor
    · intro hlt; linarith
    · intro ho; exact absurd (Nat.not_odd_iff_even.mpr hev) (not_not.mpr ho)
  · rw [hodd.neg_one_pow, neg_one_mul]
    exact ⟨fun _ => hodd, fun _ => neg_lt_zero.mpr hpos⟩

/-- Sharp repaired Observation 1 (positive sign): in any linearly ordered field `F`,
`0 < S[c]` if and only if `n - 1 - c` is even. -/
theorem obs_sc1_repaired_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n : ℕ) (c : Fin n) :
    0 < lagrangeWeight (F := F) n c ↔ Even (n - 1 - c.val) := by
  rw [lagrangeWeight_eq_inv_factorial]
  have hpos :
      0 < (((Nat.factorial c.val : ℕ) : F) * ((Nat.factorial (n - 1 - c.val) : ℕ) : F))⁻¹ := by
    apply inv_pos.mpr
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rcases Nat.even_or_odd (n - 1 - c.val) with hev | hodd
  · rw [hev.neg_one_pow, one_mul]
    exact ⟨fun _ => hev, fun _ => hpos⟩
  · rw [hodd.neg_one_pow, neg_one_mul]
    constructor
    · intro hgt; linarith
    · intro he; exact absurd (Nat.not_even_iff_odd.mpr hodd) (not_not.mpr he)

/-- For odd `n`, repaired Observation 1 agrees with the literal parity statement
`S[c] < 0 ↔ Odd c`. -/
theorem obs_sc1_odd_n {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (hn : Odd n) (c : Fin n) :
    lagrangeWeight (F := F) n c < 0 ↔ Odd c.val := by
  rw [obs_sc1_repaired_neg]
  rcases hn with ⟨k, rfl⟩
  have hc := c.isLt
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨k - 1 - m, by omega⟩
  · exact ⟨k - 1 - m, by omega⟩

/-- For even `n` (in particular every power of two `n = 2 ^ d`, `d ≥ 1`),
`S[c] < 0 ↔ Even c`. -/
theorem obs_sc1_even_n {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (hn : Even n) (c : Fin n) :
    lagrangeWeight (F := F) n c < 0 ↔ Even c.val := by
  rw [obs_sc1_repaired_neg]
  rcases hn with ⟨k, rfl⟩
  have hc := c.isLt
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨k - 1 - m, by omega⟩
  · exact ⟨k - 1 - m, by omega⟩

/-- Counterexample to the literal Observation 2 (`obs:sc2`, `main.tex:737-739`:
`S[c] = -S[n - c]`):
1. At `n = 8, c = 1`, `S[1] = 1/720 ≠ -1/5040 = -S[7]` (`n - c` is shifted by `1` from the true
   0-indexed mirror `n - 1 - c`, and is out of bounds at `c = 0`).
2. Even with the 0-indexed mirror `n - 1 - c`, for odd `n = 3, c = 1`, `S[1] = -1 ≠ 1 = -S[1]`. -/
theorem obs_sc2_literal_false_counterexample :
    lagrangeWeight (F := ℚ) 8 ⟨1, by decide⟩ ≠ -lagrangeWeight (F := ℚ) 8 ⟨7, by decide⟩ ∧
    lagrangeWeight (F := ℚ) 3 ⟨1, by decide⟩ ≠ -lagrangeWeight (F := ℚ) 3 ⟨1, by decide⟩ := by
  constructor
  · rw [lagrangeWeight_eq_inv_factorial, lagrangeWeight_eq_inv_factorial]
    norm_num [Nat.factorial]
  · rw [lagrangeWeight_eq_inv_factorial]
    norm_num [Nat.factorial]

/-- Sharp repaired Observation 2 for `lagrangeDenom`: for all `n` and `c ∈ [n]`,
`lagrangeDenom n c = (-1)^(n - 1) * lagrangeDenom n (n - 1 - c)`. -/
theorem obs_sc2_repaired_denom {R : Type*} [CommRing R] (n : ℕ) (c : Fin n) :
    lagrangeDenom (R := R) n c =
      (-1 : R) ^ (n - 1) * lagrangeDenom (R := R) n ⟨n - 1 - c.val, by omega⟩ := by
  rw [lagrangeDenom_eq_factorial, lagrangeDenom_eq_factorial]
  have hc := c.isLt
  have hsub : n - 1 - (n - 1 - c.val) = c.val := by omega
  dsimp only
  rw [hsub]
  have hpow : (-1 : R) ^ (n - 1 - c.val) = (-1 : R) ^ (n - 1) * (-1 : R) ^ c.val := by
    have hsum : (n - 1) + c.val = (n - 1 - c.val) + 2 * c.val := by omega
    rw [← pow_add, hsum, pow_add, pow_mul]
    norm_num
  rw [hpow]
  ring

/-- Sharp repaired Observation 2 for `lagrangeWeight`: for all `n` and `c ∈ [n]`,
`S[c] = (-1)^(n - 1) * S[n - 1 - c]`. -/
theorem obs_sc2_repaired_weight {F : Type*} [Field F] (n : ℕ) (c : Fin n) :
    lagrangeWeight (F := F) n c =
      (-1 : F) ^ (n - 1) * lagrangeWeight (F := F) n ⟨n - 1 - c.val, by omega⟩ := by
  rw [lagrangeWeight, lagrangeWeight, obs_sc2_repaired_denom (R := F) n c, mul_inv]
  have hpow : ((-1 : F) ^ (n - 1))⁻¹ = (-1 : F) ^ (n - 1) := by
    rcases Nat.even_or_odd (n - 1) with hev | hodd
    · rw [hev.neg_one_pow, inv_one]
    · rw [hodd.neg_one_pow, inv_neg, inv_one]
  rw [hpow]

/-- Repaired Observation 2 for even `n`: `S[c] = -S[n - 1 - c]` for all `c ∈ [n]`. -/
theorem obs_sc2_even_n {F : Type*} [Field F] {n : ℕ} (hn : Even n) (c : Fin n) :
    lagrangeWeight (F := F) n c = -lagrangeWeight (F := F) n ⟨n - 1 - c.val, by omega⟩ := by
  rw [obs_sc2_repaired_weight]
  have hodd : Odd (n - 1) := by
    rcases hn with ⟨k, rfl⟩
    have hc := c.isLt
    exact ⟨k - 1, by omega⟩
  rw [hodd.neg_one_pow, neg_one_mul]

/-- Repaired Observation 2 for balanced trees `n = 2 ^ d` (`d ≥ 1`):
`S[c] = -S[2 ^ d - 1 - c]`. -/
theorem obs_sc2_pow_two {F : Type*} [Field F] {d : ℕ} (hd : 0 < d) (c : Fin (2 ^ d)) :
    lagrangeWeight (F := F) (2 ^ d) c =
      -lagrangeWeight (F := F) (2 ^ d) ⟨2 ^ d - 1 - c.val, by omega⟩ := by
  apply obs_sc2_even_n
  have heq : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ d' => simp [Nat.pow_succ, mul_comm]
  exact ⟨2 ^ (d - 1), by omega⟩

/-! ### Section A.2: Algorithm 3 (`alg:calcsc`) — Phases 1, 2, and 3 -/

private def natSibling (i : ℕ) : ℕ :=
  if i % 2 = 0 then i + 1 else i - 1

private theorem natSibling_involutive (i : ℕ) : natSibling (natSibling i) = i := by
  unfold natSibling
  split_ifs <;> omega

private theorem two_mul_lt_pow_sub {d l : ℕ} (hl : l + 1 ≤ d) {i : ℕ}
    (hi : i < 2 ^ (d - (l + 1))) : 2 * i < 2 ^ (d - l) := by
  have hpow : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
    have : d - l = d - (l + 1) + 1 := by omega
    rw [this, Nat.pow_succ, mul_comm]
  omega

private theorem two_mul_add_one_lt_pow_sub {d l : ℕ} (hl : l + 1 ≤ d) {i : ℕ}
    (hi : i < 2 ^ (d - (l + 1))) : 2 * i + 1 < 2 ^ (d - l) := by
  have hpow : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
    have : d - l = d - (l + 1) + 1 := by omega
    rw [this, Nat.pow_succ, mul_comm]
  omega

private theorem div_two_lt_pow_sub {d l : ℕ} (hl : l < d) {i : ℕ}
    (hi : i < 2 ^ (d - l)) : i / 2 < 2 ^ (d - (l + 1)) := by
  have hpow : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
    have : d - l = d - (l + 1) + 1 := by omega
    rw [this, Nat.pow_succ, mul_comm]
  omega

private theorem natSibling_lt_pow_sub {d l : ℕ} (hl : l < d) {i : ℕ}
    (hi : i < 2 ^ (d - l)) : natSibling i < 2 ^ (d - l) := by
  have hpow : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
    have : d - l = d - (l + 1) + 1 := by omega
    rw [this, Nat.pow_succ, mul_comm]
  unfold natSibling
  split_ifs <;> omega

private theorem div_pow_lt_pow_sub {d l : ℕ} (hl : l ≤ d) {c : ℕ} (hc : c < 2 ^ d) :
    c / 2 ^ l < 2 ^ (d - l) := by
  have hmul : 2 ^ l * 2 ^ (d - l) = 2 ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l), mul_comm]
  omega

/-- Phase 1 intersection sets `S_l[i]` in Algorithm 3 (`main.tex:761-767`), indexed by height
`l ∈ {0, …, d}` from the leaves (`l = 0` is the leaf level, `l = d` is the root) and node index
`i ∈ [2 ^ (d - l)]`. -/
def phase1S (d : ℕ) : (l : ℕ) → l ≤ d → Fin (2 ^ (d - l)) → Finset ℤ
  | 0, _, c => lagrangeFactorSet (2 ^ d) ⟨c.val, by simp⟩
  | l + 1, hl, i =>
    phase1S d l (Nat.le_of_succ_le hl) ⟨2 * i.val, two_mul_lt_pow_sub hl i.isLt⟩ ∩
      phase1S d l (Nat.le_of_succ_le hl) ⟨2 * i.val + 1, two_mul_add_one_lt_pow_sub hl i.isLt⟩

/-- Exact closed form for `phase1S d l hl i`:
`S_l[i] = [(i + 1) * 2^l - 2^d, i * 2^l] \ {0}`. -/
theorem phase1S_eq_Icc_erase (d l : ℕ) (hl : l ≤ d) (i : Fin (2 ^ (d - l))) :
    phase1S d l hl i =
      (Finset.Icc ((((i.val + 1) * 2 ^ l : ℕ) : ℤ) - ((2 ^ d : ℕ) : ℤ))
        (((i.val * 2 ^ l : ℕ) : ℤ))).erase 0 := by
  induction l with
  | zero =>
    rw [phase1S, lagrangeFactorSet]
    congr 1
    ext u
    simp only [Finset.mem_Icc, pow_zero, mul_one]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  | succ l ih =>
    rw [phase1S, ih (Nat.le_of_succ_le hl) _, ih (Nat.le_of_succ_le hl) _]
    ext u
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_Icc, Nat.pow_succ]
    have h1 : ((2 * i.val + 1) * 2 ^ l : ℕ) ≤ (2 * i.val + 1 + 1) * 2 ^ l :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * i.val * 2 ^ l : ℕ) ≤ (2 * i.val + 1) * 2 ^ l :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : ((i.val + 1) * (2 ^ l * 2) : ℕ) = (2 * i.val + 1 + 1) * 2 ^ l := by ring
    have h4 : (i.val * (2 ^ l * 2) : ℕ) = 2 * i.val * 2 ^ l := by ring
    omega

/-- At the root (`l = d`), `phase1S d d le_rfl 0 = ∅`, so no factor is left behind at the root. -/
theorem phase1S_top_empty (d : ℕ) :
    phase1S d d le_rfl ⟨0, by simp⟩ = ∅ := by
  rw [phase1S_eq_Icc_erase]
  ext u
  simp only [Finset.mem_erase, Finset.mem_Icc, Finset.notMem_empty, iff_false]
  omega

/-- `0` is never a member of `phase1S d l hl i`. -/
theorem zero_not_mem_phase1S (d l : ℕ) (hl : l ≤ d) (i : Fin (2 ^ (d - l))) :
    (0 : ℤ) ∉ phase1S d l hl i := by
  rw [phase1S_eq_Icc_erase]
  exact Finset.notMem_erase 0 _

/-- Phase 1 difference tree `T_l[i] = S_l[i] \ S_{l+1}[i / 2]` in Steps 8–9 of Algorithm 3
(`main.tex:768-769`, Figure 3). -/
def phase1T (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) : Finset ℤ :=
  phase1S d l (Nat.le_of_lt hl) i \
    phase1S d (l + 1) hl ⟨i.val / 2, div_two_lt_pow_sub hl i.isLt⟩

/-- `0` is never a member of `phase1T d l hl i`. -/
theorem zero_not_mem_phase1T (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) :
    (0 : ℤ) ∉ phase1T d l hl i := by
  intro hmem
  exact zero_not_mem_phase1S d l (Nat.le_of_lt hl) i (Finset.mem_sdiff.mp hmem).1

/-- Parent `S_{l+1}[i / 2]` is always a subset of child `S_l[i]`. -/
theorem phase1S_parent_subset (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) :
    phase1S d (l + 1) hl ⟨i.val / 2, by
      have hpow : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
        have : d - l = d - (l + 1) + 1 := by omega
        rw [this, Nat.pow_succ, mul_comm]
      have := i.isLt
      omega⟩ ⊆ phase1S d l (Nat.le_of_lt hl) i := by
  rw [phase1S]
  rcases Nat.even_or_odd i.val with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hidx : (⟨2 * (i.val / 2), two_mul_lt_pow_sub hl (div_two_lt_pow_sub hl i.isLt)⟩ :
        Fin (2 ^ (d - l))) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]
    exact Finset.inter_subset_left
  · have hidx : (⟨2 * (i.val / 2) + 1,
        two_mul_add_one_lt_pow_sub hl (div_two_lt_pow_sub hl i.isLt)⟩ :
        Fin (2 ^ (d - l))) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]
    exact Finset.inter_subset_right

/-- Exact product decomposition of `S_l[i]` into `T_l[i]` and parent `S_{l+1}[i / 2]`. -/
theorem prod_phase1T_mul_parent {R : Type*} [CommRing R] (d l : ℕ) (hl : l < d)
    (i : Fin (2 ^ (d - l))) :
    (∏ u ∈ phase1T d l hl i, (u : R)) *
        (∏ u ∈ phase1S d (l + 1) hl ⟨i.val / 2, by
          have hpow : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
            have : d - l = d - (l + 1) + 1 := by omega
            rw [this, Nat.pow_succ, mul_comm]
          have := i.isLt
          omega⟩, (u : R)) =
      ∏ u ∈ phase1S d l (Nat.le_of_lt hl) i, (u : R) := by
  rw [phase1T]
  exact Finset.prod_sdiff (phase1S_parent_subset d l hl i)

/-- Telescoping Phase 1 factorization (`main.tex:731`): for every leaf `c ∈ [2 ^ d]`, the product
of `phase1T` along the path from leaf `c` to the root equals `lagrangeDenom (2 ^ d) c`. -/
theorem prod_phase1T_path {R : Type*} [CommRing R] (d : ℕ) (c : Fin (2 ^ d)) :
    (∏ k : Fin d,
        ∏ u ∈ phase1T d k.val k.isLt
          ⟨c.val / 2 ^ k.val, by
            have hmul : 2 ^ k.val * 2 ^ (d - k.val) = 2 ^ d := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt k.isLt)]
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k.val), mul_comm]
            have := c.isLt
            omega⟩,
          (u : R)) = lagrangeDenom (R := R) (2 ^ d) c := by
  suffices ∀ (m : ℕ) (hm : m ≤ d),
      (∏ k : Fin m,
          ∏ u ∈ phase1T d k.val (lt_of_lt_of_le k.isLt hm)
            ⟨c.val / 2 ^ k.val, div_pow_lt_pow_sub (le_of_lt (lt_of_lt_of_le k.isLt hm)) c.isLt⟩,
            (u : R)) *
        (∏ u ∈ phase1S d m hm ⟨c.val / 2 ^ m, div_pow_lt_pow_sub hm c.isLt⟩, (u : R)) =
      ∏ u ∈ phase1S d 0 (Nat.zero_le d) ⟨c.val, by simp⟩, (u : R) by
    have hfull := this d le_rfl
    have htop_idx : (⟨c.val / 2 ^ d, div_pow_lt_pow_sub le_rfl c.isLt⟩ : Fin (2 ^ (d - d))) =
        ⟨0, by simp⟩ := Fin.ext (Nat.div_eq_of_lt c.isLt)
    rw [htop_idx, phase1S_top_empty, Finset.prod_empty, mul_one, phase1S] at hfull
    rw [hfull, ← lagrangeDenom_eq_prod_factorSet]
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero, Nat.div_one]
  | succ m ih =>
    intro hm
    rw [Fin.prod_univ_castSucc, mul_assoc]
    have hdiv : (c.val / 2 ^ m) / 2 = c.val / 2 ^ (m + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hstep := prod_phase1T_mul_parent (R := R) d m hm
      ⟨c.val / 2 ^ m, div_pow_lt_pow_sub (Nat.le_of_succ_le hm) c.isLt⟩
    have hidx :
        (⟨(c.val / 2 ^ m) / 2,
          div_two_lt_pow_sub hm (div_pow_lt_pow_sub (Nat.le_of_succ_le hm) c.isLt)⟩ :
            Fin (2 ^ (d - (m + 1)))) =
        ⟨c.val / 2 ^ (m + 1), div_pow_lt_pow_sub hm c.isLt⟩ := Fin.ext hdiv
    rw [hidx] at hstep
    dsimp only [Fin.val_castSucc, Fin.val_last]
    rw [hstep]
    exact ih (Nat.le_of_succ_le hm)

/-- Phase 2 of Algorithm 3 (`main.tex:773-778`, sibling swap): swaps every sibling pair
`(2 * j, 2 * j + 1)` at each level `l < d` so that Algorithm 1's sibling-path traversal hits
every factor of `S[c]`. -/
def phase2T (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) : Finset ℤ :=
  phase1T d l hl ⟨natSibling i.val, natSibling_lt_pow_sub hl i.isLt⟩

/-- `0` is never a member of `phase2T d l hl i`. -/
theorem zero_not_mem_phase2T (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) :
    (0 : ℤ) ∉ phase2T d l hl i :=
  zero_not_mem_phase1T d l hl ⟨natSibling i.val, natSibling_lt_pow_sub hl i.isLt⟩

/-- In any characteristic-zero integral domain, the product over `phase2T d l hl i` is nonzero. -/
theorem prod_phase2T_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) :
    ∏ u ∈ phase2T d l hl i, (u : R) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro u hu h0
  have hu0 : u = 0 := Int.cast_eq_zero.mp h0
  exact zero_not_mem_phase2T d l hl i (hu0 ▸ hu)

/-- Counterexample to the literal adjacent swap loop `T_l[i], T_l[i + 1] = T_l[i + 1], T_l[i]` for
`i ∈ [|S_l| / 2]` in Algorithm 3 (`main.tex:776`): at `d = 2, l = 0` (`|S_0| = 4`, loop
`i = 0, 1`), the literal loop swaps `(0, 1)` then `(1, 2)`, leaving index `1` with `{-1}` and
index `3` unswapped as `{3}`, whereas sibling-swapped `phase2T` puts `{-3}` at index `1` and
`{-1}` at index `3`. -/
theorem alg3_literal_swap_counterexample :
    let init : Fin 4 → Finset ℤ := fun i => phase1T 2 0 (by decide) i
    let after0 : Fin 4 → Finset ℤ := fun j =>
      if j.val = 0 then init ⟨1, by decide⟩
      else if j.val = 1 then init ⟨0, by decide⟩
      else init j
    let after1 : Fin 4 → Finset ℤ := fun j =>
      if j.val = 1 then after0 ⟨2, by decide⟩
      else if j.val = 2 then after0 ⟨1, by decide⟩
      else after0 j
    after1 ⟨1, by decide⟩ ≠ phase2T 2 0 (by decide) ⟨1, by decide⟩ ∧
    after1 ⟨3, by decide⟩ ≠ phase2T 2 0 (by decide) ⟨3, by decide⟩ := by
  decide

/-- Cumulative target scaling factor `shadowTargetScale d l hl i = (∏_{u ∈ phase2T d l i} u)⁻¹`
that each non-root node of the shadow-scaled ciphertext tree `C` is designed to carry. -/
def shadowTargetScale {F : Type*} [Field F] (d l : ℕ) (hl : l < d)
    (i : Fin (2 ^ (d - l))) : F :=
  (∏ u ∈ phase2T d l hl i, (u : F))⁻¹

/-- Phase 3 shadow-tree multiplier `M_l[i]` produced by Algorithm 3 (`main.tex:780-788`, with the
top-down loop running down to `l = 1` and `l = 0` handled in Lines 16–17):
* at leaves (`l = 0`): `(∏ T_0[i])⁻¹`;
* at internal non-root nodes (`l + 1 < d`):
  `(∏ T_{l+1}[i] / (∏ T_l[2i] * ∏ T_l[2i + 1]))⁻¹`. -/
def shadowMultiplier {F : Type*} [Field F] (d : ℕ) :
    (l : ℕ) → l < d → Fin (2 ^ (d - l)) → F
  | 0, hl, i => shadowTargetScale d 0 hl i
  | l + 1, hl, i =>
    ((∏ u ∈ phase2T d (l + 1) hl i, (u : F)) /
      ((∏ u ∈ phase2T d l (Nat.lt_of_succ_lt hl)
          ⟨2 * i.val, two_mul_lt_pow_sub (Nat.le_of_lt hl) i.isLt⟩, (u : F)) *
       (∏ u ∈ phase2T d l (Nat.lt_of_succ_lt hl)
          ⟨2 * i.val + 1, two_mul_add_one_lt_pow_sub (Nat.le_of_lt hl) i.isLt⟩, (u : F))))⁻¹

private theorem shadowTargetScale_congr {F : Type*} [Field F] {d l₁ l₂ : ℕ}
    (h₁ : l₁ < d) (h₂ : l₂ < d) (hl : l₁ = l₂)
    (i₁ : Fin (2 ^ (d - l₁))) (i₂ : Fin (2 ^ (d - l₂))) (hi : i₁.val = i₂.val) :
    shadowTargetScale (F := F) d l₁ h₁ i₁ = shadowTargetScale (F := F) d l₂ h₂ i₂ := by
  subst hl
  congr 1
  exact Fin.ext hi

private theorem shadowMultiplier_congr {F : Type*} [Field F] {d l₁ l₂ : ℕ}
    (h₁ : l₁ < d) (h₂ : l₂ < d) (hl : l₁ = l₂)
    (i₁ : Fin (2 ^ (d - l₁))) (i₂ : Fin (2 ^ (d - l₂))) (hi : i₁.val = i₂.val) :
    shadowMultiplier (F := F) d l₁ h₁ i₁ = shadowMultiplier (F := F) d l₂ h₂ i₂ := by
  subst hl
  congr 1
  exact Fin.ext hi

/-- Cancellation identity at every internal node of the shadow tree: multiplying the two children's
`shadowTargetScale` factors by `shadowMultiplier d (l + 1) hl i` produces the parent's exact
`shadowTargetScale d (l + 1) hl i`. -/
theorem shadowMultiplier_succ_mul_children {F : Type*} [Field F] [CharZero F]
    (d l : ℕ) (hl : l + 1 < d) (i : Fin (2 ^ (d - (l + 1)))) :
    shadowTargetScale (F := F) d l (Nat.lt_of_succ_lt hl)
        ⟨2 * i.val, by
          have hpow : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
            have : d - l = d - (l + 1) + 1 := by omega
            rw [this, Nat.pow_succ, mul_comm]
          have := i.isLt
          omega⟩ *
      shadowTargetScale (F := F) d l (Nat.lt_of_succ_lt hl)
        ⟨2 * i.val + 1, by
          have hpow : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
            have : d - l = d - (l + 1) + 1 := by omega
            rw [this, Nat.pow_succ, mul_comm]
          have := i.isLt
          omega⟩ *
      shadowMultiplier (F := F) d (l + 1) hl i =
    shadowTargetScale (F := F) d (l + 1) hl i := by
  simp only [shadowTargetScale, shadowMultiplier]
  have hp : ∏ u ∈ phase2T d (l + 1) hl i, (u : F) ≠ 0 :=
    prod_phase2T_ne_zero d (l + 1) hl i
  have hL : ∏ u ∈ phase2T d l (Nat.lt_of_succ_lt hl)
      ⟨2 * i.val, two_mul_lt_pow_sub (Nat.le_of_lt hl) i.isLt⟩, (u : F) ≠ 0 :=
    prod_phase2T_ne_zero d l (Nat.lt_of_succ_lt hl) _
  have hR : ∏ u ∈ phase2T d l (Nat.lt_of_succ_lt hl)
      ⟨2 * i.val + 1, two_mul_add_one_lt_pow_sub (Nat.le_of_lt hl) i.isLt⟩, (u : F) ≠ 0 :=
    prod_phase2T_ne_zero d l (Nat.lt_of_succ_lt hl) _
  field_simp [hp, hL, hR]

/-! ### Section A.3: Shadow-Tree Algorithms 1 and 2 (`main.tex:567, 795-821`) -/

private theorem shadowPos_lt {d : ℕ} (v : TreeNode d) :
    v.pos.val < 2 ^ (d - (d - v.level.val)) := by
  have hlv := v.level.isLt
  have heq : d - (d - v.level.val) = v.level.val := by omega
  rw [heq]
  exact v.pos.isLt

private def shadowTree1ValGo {F : Type*} [Field F] (d : ℕ) (x : F) :
    (h : ℕ) → (u : TreeNode d) → d - u.level.val = h → 0 < u.level.val → F
  | 0, u, hh, hu =>
    (x - (u.pos.val : F)) *
      shadowMultiplier (F := F) d 0 (by omega)
        ⟨u.pos.val, Nat.lt_of_lt_of_eq u.pos.isLt (by
          have hlv : u.level.val = d := by have := u.level.isLt; omega
          rw [hlv, Nat.sub_zero])⟩
  | h + 1, u, hh, hu =>
    have hlt : u.level.val < d := by omega
    shadowTree1ValGo d x h (u.leftChild hlt) (by rw [TreeNode.level_val_leftChild]; omega)
        (by rw [TreeNode.level_val_leftChild]; omega) *
      shadowTree1ValGo d x h (u.rightChild hlt) (by rw [TreeNode.level_val_rightChild]; omega)
        (by rw [TreeNode.level_val_rightChild]; omega) *
      shadowMultiplier (F := F) d (h + 1) (by omega)
        ⟨u.pos.val, Nat.lt_of_lt_of_eq u.pos.isLt (by
          have hlv : d - (h + 1) = u.level.val := by have := u.level.isLt; omega
          rw [hlv])⟩

/-- Shadow-scaled bottom-up product tree `C` (`main.tex:567, 795-809`): every non-root leaf `c` is
scaled by `shadowMultiplier d 0 _ c`, and every non-root internal node multiplies the product of
its two children by `shadowMultiplier d (d - v.level) _ v.pos`. -/
def shadowTree1Val {F : Type*} [Field F] (d : ℕ) (x : F)
    (v : TreeNode d) (hv : 0 < v.level.val) : F :=
  shadowTree1ValGo d x (d - v.level.val) v rfl hv

/-- Leaf value of `shadowTree1Val d x` is `(x - c) * shadowMultiplier d 0 _ c`. -/
theorem shadowTree1Val_leaf {F : Type*} [Field F] (d : ℕ) (hd : 0 < d) (x : F)
    (c : Fin (2 ^ d)) :
    shadowTree1Val d x (TreeNode.leaf c) (by rw [TreeNode.level_leaf, Fin.val_last]; exact hd) =
      (x - (c.val : F)) * shadowMultiplier (F := F) d 0 hd ⟨c.val, by simp⟩ := by
  have h0 : d - (TreeNode.leaf c).level.val = 0 := by
    rw [TreeNode.level_leaf, Fin.val_last, Nat.sub_self]
  have hgo : ∀ (k : ℕ) (u : TreeNode d) (hk : d - u.level.val = k) (hu : 0 < u.level.val),
      shadowTree1ValGo d x k u hk hu = shadowTree1Val d x u hu :=
    fun k u hk hu => by subst hk; rfl
  rw [← hgo 0 (TreeNode.leaf c) h0 _, shadowTree1ValGo]
  simp only [TreeNode.pos_val_leaf]

/-- Internal non-root node recursion of `shadowTree1Val d x`. -/
theorem shadowTree1Val_internal {F : Type*} [Field F] (d : ℕ) (x : F)
    (v : TreeNode d) (hv_pos : 0 < v.level.val) (hv_lt : v.level.val < d) :
    shadowTree1Val d x v hv_pos =
      shadowTree1Val d x (v.leftChild hv_lt) (by rw [TreeNode.level_val_leftChild]; omega) *
        shadowTree1Val d x (v.rightChild hv_lt) (by rw [TreeNode.level_val_rightChild]; omega) *
        shadowMultiplier (F := F) d (d - v.level.val) (by omega)
          ⟨v.pos.val, by
            have := v.level.isLt
            have heq : d - (d - v.level.val) = v.level.val := by omega
            rw [heq]; exact v.pos.isLt⟩ := by
  have hsub : ∃ h, d - v.level.val = h + 1 := ⟨d - v.level.val - 1, by omega⟩
  rcases hsub with ⟨h, hh⟩
  have hL : d - (v.leftChild hv_lt).level.val = h := by rw [TreeNode.level_val_leftChild]; omega
  have hR : d - (v.rightChild hv_lt).level.val = h := by rw [TreeNode.level_val_rightChild]; omega
  have hgo : ∀ (k : ℕ) (u : TreeNode d) (hk : d - u.level.val = k) (hu : 0 < u.level.val),
      shadowTree1ValGo d x k u hk hu = shadowTree1Val d x u hu :=
    fun k u hk hu => by subst hk; rfl
  rw [← hgo (h + 1) v hh hv_pos, shadowTree1ValGo,
    hgo h (v.leftChild hv_lt) hL _, hgo h (v.rightChild hv_lt) hR _]
  congr 1
  exact shadowMultiplier_congr _ _ hh.symm _ _ rfl

/-- **Key Shadow-Tree Invariant**: in any characteristic-zero field `F`, every non-root node `v`
of `shadowTree1Val d x` equals the unscaled subtree product `tree1Val d x v` times the exact
target scaling factor `shadowTargetScale d (d - v.level) v.pos`. -/
theorem shadowTree1Val_eq_scaled {F : Type*} [Field F] [CharZero F] (d : ℕ) (x : F)
    (v : TreeNode d) (hv : 0 < v.level.val) :
    shadowTree1Val d x v hv =
      tree1Val d x v *
        shadowTargetScale (F := F) d (d - v.level.val) (by omega)
          ⟨v.pos.val, by
            have := v.level.isLt
            have heq : d - (d - v.level.val) = v.level.val := by omega
            rw [heq]; exact v.pos.isLt⟩ := by
  suffices ∀ (h : ℕ) (u : TreeNode d) (hh : d - u.level.val = h) (hu : 0 < u.level.val),
      shadowTree1Val d x u hu =
        tree1Val d x u *
          shadowTargetScale (F := F) d (d - u.level.val) (by omega) ⟨u.pos.val, shadowPos_lt u⟩ from
    this (d - v.level.val) v rfl hv
  intro h
  induction h with
  | zero =>
    intro u hh hu
    have hlv : u.level = Fin.last d :=
      Fin.ext (by have := u.level.isLt; simp only [Fin.val_last]; omega)
    have hlv_val : u.level.val = d := by rw [hlv, Fin.val_last]
    let c : Fin (2 ^ d) := ⟨u.pos.val, Nat.lt_of_lt_of_eq u.pos.isLt (congrArg (2 ^ ·) hlv_val)⟩
    have hu_eq : u = TreeNode.leaf c := by
      apply TreeNode.ext_val
      · rw [TreeNode.level_leaf]; exact hlv
      · rw [TreeNode.pos_val_leaf]
    have hd : 0 < d := by omega
    have hleaf_eq :
        ∀ (w : TreeNode d) (hw : 0 < w.level.val), w = TreeNode.leaf c →
          shadowTree1Val d x w hw =
            tree1Val d x w *
              shadowTargetScale (F := F) d (d - w.level.val) (by omega)
                ⟨w.pos.val, shadowPos_lt w⟩ := by
      rintro _ hw rfl
      rw [shadowTree1Val_leaf d hd x c, tree1Val_leaf, shadowMultiplier]
      congr 1
      refine shadowTargetScale_congr _ _ ?_ _ _ ?_
      · rw [TreeNode.level_leaf, Fin.val_last, Nat.sub_self]
      · simp only [TreeNode.pos_val_leaf]
    exact hleaf_eq u hu hu_eq
  | succ h ih =>
    intro u hh hu
    have hlt : u.level.val < d := by omega
    have hL_pos : 0 < (u.leftChild hlt).level.val := by rw [TreeNode.level_val_leftChild]; omega
    have hR_pos : 0 < (u.rightChild hlt).level.val := by rw [TreeNode.level_val_rightChild]; omega
    have hL_lvl : d - (u.leftChild hlt).level.val = h := by
      rw [TreeNode.level_val_leftChild]; omega
    have hR_lvl : d - (u.rightChild hlt).level.val = h := by
      rw [TreeNode.level_val_rightChild]; omega
    have hu_pos_lt : u.pos.val < 2 ^ (d - (h + 1)) := by
      have hlv : d - (h + 1) = u.level.val := by have := u.level.isLt; omega
      rw [hlv]; exact u.pos.isLt
    rw [shadowTree1Val_internal d x u hu hlt,
      tree1Val_internal d x u hlt,
      ih (u.leftChild hlt) hL_lvl hL_pos,
      ih (u.rightChild hlt) hR_lvl hR_pos]
    have hmul :
        (tree1Val d x (u.leftChild hlt) *
            shadowTargetScale (F := F) d (d - (u.leftChild hlt).level.val) (by omega)
              ⟨(u.leftChild hlt).pos.val, shadowPos_lt (u.leftChild hlt)⟩) *
          (tree1Val d x (u.rightChild hlt) *
            shadowTargetScale (F := F) d (d - (u.rightChild hlt).level.val) (by omega)
              ⟨(u.rightChild hlt).pos.val, shadowPos_lt (u.rightChild hlt)⟩) *
          shadowMultiplier (F := F) d (d - u.level.val) (by omega) ⟨u.pos.val, shadowPos_lt u⟩ =
        (tree1Val d x (u.leftChild hlt) * tree1Val d x (u.rightChild hlt)) *
          (shadowTargetScale (F := F) d (d - (u.leftChild hlt).level.val) (by omega)
              ⟨(u.leftChild hlt).pos.val, shadowPos_lt (u.leftChild hlt)⟩ *
            shadowTargetScale (F := F) d (d - (u.rightChild hlt).level.val) (by omega)
              ⟨(u.rightChild hlt).pos.val, shadowPos_lt (u.rightChild hlt)⟩ *
            shadowMultiplier (F := F) d (d - u.level.val) (by omega)
              ⟨u.pos.val, shadowPos_lt u⟩) := by
      ring
    rw [hmul]
    congr 1
    have hL_eq :
        shadowTargetScale (F := F) d (d - (u.leftChild hlt).level.val) (by omega)
          ⟨(u.leftChild hlt).pos.val, shadowPos_lt (u.leftChild hlt)⟩ =
        shadowTargetScale (F := F) d h (by omega)
          ⟨2 * u.pos.val, two_mul_lt_pow_sub (by omega) hu_pos_lt⟩ :=
      shadowTargetScale_congr _ _ hL_lvl _ _ (TreeNode.pos_val_leftChild u hlt)
    have hR_eq :
        shadowTargetScale (F := F) d (d - (u.rightChild hlt).level.val) (by omega)
          ⟨(u.rightChild hlt).pos.val, shadowPos_lt (u.rightChild hlt)⟩ =
        shadowTargetScale (F := F) d h (by omega)
          ⟨2 * u.pos.val + 1, two_mul_add_one_lt_pow_sub (by omega) hu_pos_lt⟩ :=
      shadowTargetScale_congr _ _ hR_lvl _ _ (TreeNode.pos_val_rightChild u hlt)
    have hM_eq :
        shadowMultiplier (F := F) d (d - u.level.val) (by omega) ⟨u.pos.val, shadowPos_lt u⟩ =
        shadowMultiplier (F := F) d (h + 1) (by omega) ⟨u.pos.val, hu_pos_lt⟩ :=
      shadowMultiplier_congr _ _ hh _ _ rfl
    have hT_eq :
        shadowTargetScale (F := F) d (d - u.level.val) (by omega) ⟨u.pos.val, shadowPos_lt u⟩ =
        shadowTargetScale (F := F) d (h + 1) (by omega) ⟨u.pos.val, hu_pos_lt⟩ :=
      shadowTargetScale_congr _ _ hh _ _ rfl
    rw [hL_eq, hR_eq, hM_eq, hT_eq]
    exact shadowMultiplier_succ_mul_children (F := F) d h (by omega) ⟨u.pos.val, hu_pos_lt⟩

/-- Shadow-tree Algorithm 1 (`main.tex:567, 795-809`): multiplies the `d` siblings of `leafPath c`
in `shadowTree1Val`, starting from `1` with **no** separate `S[c]⁻¹` multiplication. -/
def shadowAlg1Eval {F : Type*} [Field F] (d : ℕ) (x : F) (c : Fin (2 ^ d)) : F :=
  Fin.foldl d
    (fun acc k =>
      acc * shadowTree1Val d x ((leafPath c k).sibling (leafPath_level_pos c k))
        (by rw [TreeNode.level_sibling]; exact leafPath_level_pos c k))
    1

private theorem fin_foldl_mul_one {R : Type*} [CommMonoid R] (d : ℕ) (f : Fin d → R) :
    Fin.foldl d (fun acc k => acc * f k) 1 = ∏ k : Fin d, f k := by
  have h : ∀ (m : ℕ) (g : Fin m → R) (init : R),
      Fin.foldl m (fun acc k => acc * g k) init = init * ∏ k : Fin m, g k := by
    intro m
    induction m with
    | zero => intro g init; simp
    | succ m ih => intro g init; rw [Fin.foldl_succ, ih, Fin.prod_univ_succ, mul_assoc]
  rw [h, one_mul]

private theorem prod_shadowTargetScale_siblings {F : Type*} [Field F] (d : ℕ) (c : Fin (2 ^ d)) :
    (∏ k : Fin d,
        shadowTargetScale (F := F) d
          (d - ((leafPath c k).sibling (leafPath_level_pos c k)).level.val)
          (by rw [TreeNode.level_sibling]; have := leafPath_level_pos c k; omega)
          ⟨((leafPath c k).sibling (leafPath_level_pos c k)).pos.val,
            shadowPos_lt ((leafPath c k).sibling (leafPath_level_pos c k))⟩) =
      lagrangeWeight (F := F) (2 ^ d) c := by
  rw [lagrangeWeight, ← prod_phase1T_path (R := F) d c, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hheight : d - ((leafPath c k).sibling (leafPath_level_pos c k)).level.val = k.val := by
    rw [TreeNode.level_sibling, leafPath_level_val]
    omega
  have hpos : ((leafPath c k).sibling (leafPath_level_pos c k)).pos.val =
      natSibling (c.val / 2 ^ k.val) := by
    rw [TreeNode.pos_val_sibling, leafPath_pos_val, natSibling]
  have hsc := shadowTargetScale_congr (F := F) (d := d)
    (h₁ := by rw [TreeNode.level_sibling]; have := leafPath_level_pos c k; omega)
    (h₂ := k.isLt) hheight
    ⟨((leafPath c k).sibling (leafPath_level_pos c k)).pos.val,
      shadowPos_lt ((leafPath c k).sibling (leafPath_level_pos c k))⟩
    ⟨natSibling (c.val / 2 ^ k.val),
      natSibling_lt_pow_sub k.isLt (div_pow_lt_pow_sub (le_of_lt k.isLt) c.isLt)⟩
    hpos
  rw [hsc, shadowTargetScale, phase2T]
  congr 3
  apply Fin.ext
  dsimp only
  exact natSibling_involutive (c.val / 2 ^ k.val)

/-- **Main Shadow-Tree Algorithm 1 Theorem (`main.tex:567, 795-809`)**: in any characteristic-zero
field `F`, `shadowAlg1Eval d x c` computes the exact Lagrange basis polynomial `P_c(x)` for every
`x : F` without any final `S[c]⁻¹` multiplication. -/
theorem shadowAlg1Eval_eq_eval_lagrangePoly {F : Type*} [Field F] [CharZero F]
    (d : ℕ) (x : F) (c : Fin (2 ^ d)) :
    shadowAlg1Eval d x c = (lagrangePoly (F := F) (2 ^ d) c).eval x := by
  rw [shadowAlg1Eval, fin_foldl_mul_one, eval_lagrangePoly]
  have hterm :
      (∏ k : Fin d,
          shadowTree1Val d x ((leafPath c k).sibling (leafPath_level_pos c k))
            (by rw [TreeNode.level_sibling]; exact leafPath_level_pos c k)) =
      (∏ k : Fin d, tree1Val d x ((leafPath c k).sibling (leafPath_level_pos c k))) *
        (∏ k : Fin d,
          shadowTargetScale (F := F) d
            (d - ((leafPath c k).sibling (leafPath_level_pos c k)).level.val)
            (by rw [TreeNode.level_sibling]; have := leafPath_level_pos c k; omega)
            ⟨((leafPath c k).sibling (leafPath_level_pos c k)).pos.val,
              shadowPos_lt ((leafPath c k).sibling (leafPath_level_pos c k))⟩) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => shadowTree1Val_eq_scaled d x _ _
  rw [hterm, prod_shadowTargetScale_siblings, lagrangeWeight, mul_comm]
  congr 1
  calc
    ∏ k : Fin d, tree1Val d x ((leafPath c k).sibling (leafPath_level_pos c k)) =
      ∏ k : Fin d, ∏ j ∈ subtreeLeaves ((leafPath c k).sibling (leafPath_level_pos c k)),
        (x - (j.val : F)) :=
      Finset.prod_congr rfl fun k _ => tree1Val_eq_prod d x _
    _ = ∏ j ∈ Finset.univ.erase c, (x - (j.val : F)) :=
      prod_subtreeLeaves_siblings (fun j : Fin (2 ^ d) => x - (j.val : F)) c

/-- **One-hot correctness of Shadow-Tree Algorithm 1**: for every characteristic-zero field `F`
and category `a ∈ [2 ^ d]`, `shadowAlg1Eval d a = oneHot a`. -/
theorem shadowAlg1Eval_eq_oneHot {F : Type*} [Field F] [CharZero F] (d : ℕ) (a : Fin (2 ^ d)) :
    shadowAlg1Eval d (a.val : F) = oneHot a := by
  funext c
  rw [shadowAlg1Eval_eq_eval_lagrangePoly, eval_lagrangePoly_eq_oneHot]

/-- Shadow-tree Algorithm 2 top-down tree `T₂` (`main.tex:567`): `T₂.root = 1` and every non-root
node satisfies `T₂(v) = T₂(v.parent) * shadowTree1Val d x v.sibling`. -/
def shadowTree2Val {F : Type*} [Field F] (d : ℕ) (x : F) : TreeNode d → F :=
  fun v =>
    let rec go : (l : ℕ) → (u : TreeNode d) → u.level.val = l → F
      | 0, _, _ => 1
      | l + 1, u, hl =>
        have hu : 0 < u.level.val := by omega
        go l (u.parent hu) (by rw [TreeNode.level_val_parent]; omega) *
          shadowTree1Val d x (u.sibling hu) (by rw [TreeNode.level_sibling]; exact hu)
    go v.level.val v rfl

/-- Root value of `shadowTree2Val` is `1`. -/
@[simp] theorem shadowTree2Val_root {F : Type*} [Field F] (d : ℕ) (x : F) :
    shadowTree2Val d x (TreeNode.root d) = 1 := by
  have h0 : (TreeNode.root d).level.val = 0 := by rw [TreeNode.level_root]
  have hgo : ∀ (k : ℕ) (u : TreeNode d) (hk : u.level.val = k),
      shadowTree2Val.go d x k u hk = shadowTree2Val d x u := fun k u hk => by subst hk; rfl
  rw [← hgo 0 (TreeNode.root d) h0, shadowTree2Val.go]

/-- Non-root node recursion of `shadowTree2Val`. -/
theorem shadowTree2Val_nonroot {F : Type*} [Field F] (d : ℕ) (x : F)
    (v : TreeNode d) (hv : 0 < v.level.val) :
    shadowTree2Val d x v =
      shadowTree2Val d x (v.parent hv) *
        shadowTree1Val d x (v.sibling hv) (by rw [TreeNode.level_sibling]; exact hv) := by
  have hsub : ∃ l, v.level.val = l + 1 := ⟨v.level.val - 1, by omega⟩
  rcases hsub with ⟨l, hl⟩
  have hP : (v.parent hv).level.val = l := by rw [TreeNode.level_val_parent]; omega
  have hgo : ∀ (k : ℕ) (u : TreeNode d) (hk : u.level.val = k),
      shadowTree2Val.go d x k u hk = shadowTree2Val d x u := fun k u hk => by subst hk; rfl
  rw [← hgo (l + 1) v hl, shadowTree2Val.go, hgo l (v.parent hv) hP]

/-- Shadow-tree Algorithm 2 output (`main.tex:567`): simply reads leaf `c` of `shadowTree2Val`,
with **no** final multiplication by `S[c]⁻¹`. -/
def shadowAlg2Eval {F : Type*} [Field F] (d : ℕ) (x : F) (c : Fin (2 ^ d)) : F :=
  shadowTree2Val d x (TreeNode.leaf c)

/-- **Main Shadow-Tree Algorithm 2 Theorem (`main.tex:567`)**: in any characteristic-zero field
`F`, `shadowAlg2Eval d x c` equals `shadowAlg1Eval d x c = (lagrangePoly (2 ^ d) c).eval x` for
all `x : F`. -/
theorem shadowAlg2Eval_eq_eval_lagrangePoly {F : Type*} [Field F] [CharZero F]
    (d : ℕ) (x : F) (c : Fin (2 ^ d)) :
    shadowAlg2Eval d x c = (lagrangePoly (F := F) (2 ^ d) c).eval x := by
  rw [← shadowAlg1Eval_eq_eval_lagrangePoly, shadowAlg1Eval, fin_foldl_mul_one, shadowAlg2Eval]
  suffices ∀ (m : ℕ) (hm : m ≤ d),
      shadowTree2Val d x (leafAncestor c ⟨m, Nat.lt_succ_of_le hm⟩) =
        ∏ k : Fin m,
          shadowTree1Val d x
            ((leafPath c ⟨d - m + k.val, by omega⟩).sibling
              (leafPath_level_pos c ⟨d - m + k.val, by omega⟩))
            (by rw [TreeNode.level_sibling]; exact leafPath_level_pos c _) by
    have hfull := this d le_rfl
    have hleaf : leafAncestor c ⟨d, Nat.lt_succ_self d⟩ = TreeNode.leaf c := by
      simpa only [Fin.last] using leafAncestor_last c
    rw [hleaf] at hfull
    rw [hfull]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk : (⟨d - d + k.val, by omega⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
    congr 2
    exact congrArg (leafPath c) hk
  intro m
  induction m with
  | zero =>
    intro hm
    have hroot : leafAncestor c ⟨0, Nat.lt_succ_of_le hm⟩ = TreeNode.root d := leafAncestor_zero c
    rw [hroot, shadowTree2Val_root, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    intro hm
    have hv : 0 < (leafAncestor c ⟨m + 1, Nat.lt_succ_of_le hm⟩).level.val := by
      rw [leafAncestor_level]; exact Nat.succ_pos m
    rw [shadowTree2Val_nonroot d x _ hv]
    have hpar : (leafAncestor c ⟨m + 1, Nat.lt_succ_of_le hm⟩).parent hv =
        leafAncestor c ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := by
      apply TreeNode.ext_val
      · apply Fin.ext
        rw [TreeNode.level_val_parent, leafAncestor_level, leafAncestor_level]
        dsimp only; omega
      · rw [TreeNode.pos_val_parent, leafAncestor_pos_val, leafAncestor_pos_val,
          Nat.div_div_eq_div_mul]
        congr 1
        have hsub : d - m = d - (m + 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]
    rw [hpar, ih (Nat.le_of_succ_le hm), Fin.prod_univ_succ, mul_comm]
    congr 1
    · have hlp : leafAncestor c ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          leafPath c ⟨d - (m + 1) + (0 : Fin (m + 1)).val, by simp only [Fin.val_zero]; omega⟩ := by
        apply TreeNode.ext_val
        · apply Fin.ext
          rw [leafAncestor_level, leafPath_level_val]
          simp only [Fin.val_zero]
          omega
        · rw [leafAncestor_pos_val, leafPath_pos_val]
          simp only [Fin.val_zero, add_zero]
      congr 2
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hk : (⟨d - m + k.val, by omega⟩ : Fin d) =
          ⟨d - (m + 1) + k.succ.val, by simp only [Fin.val_succ]; omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      congr 2
      exact congrArg (leafPath c) hk

/-- **One-hot correctness of Shadow-Tree Algorithm 2**: for every characteristic-zero field `F`
and category `a ∈ [2 ^ d]`, `shadowAlg2Eval d a = oneHot a`. -/
theorem shadowAlg2Eval_eq_oneHot {F : Type*} [Field F] [CharZero F] (d : ℕ) (a : Fin (2 ^ d)) :
    shadowAlg2Eval d (a.val : F) = oneHot a := by
  funext c
  rw [shadowAlg2Eval_eq_eval_lagrangePoly, eval_lagrangePoly_eq_oneHot]

/-! ### Explicit arithmetic circuit & ExactHE invariance for Shadow-Tree Algorithm 1 -/

private def shadowLeafCircuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    Circuit (arithSignature F) 1 (2 ^ d) :=
  go (2 ^ d) le_rfl
where
  go : (k : ℕ) → k ≤ 2 ^ d → Circuit (arithSignature F) 1 k
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | k + 1, hk =>
      (go k (Nat.le_of_succ_le hk)).append
        ((scaleConstCircuit
            (shadowMultiplier (F := F) d 0 hd ⟨k, by rw [Nat.sub_zero]; exact hk⟩)).comp
          (shiftConstCircuit (k : F)))

private theorem shadowLeafCircuit_eval {F : Type*} [Field F] (d : ℕ) (hd : 0 < d)
    (x : Fin 1 → F) (c : Fin (2 ^ d)) :
    (shadowLeafCircuit F d hd).eval (arithInterpretation F) x c =
      shadowTree1Val d (x 0) (TreeNode.leaf c)
        (by rw [TreeNode.level_leaf, Fin.val_last]; exact hd) := by
  rw [shadowTree1Val_leaf d hd (x 0) c]
  suffices ∀ (k : ℕ) (hk : k ≤ 2 ^ d) (i : Fin k),
      (shadowLeafCircuit.go F d hd k hk).eval (arithInterpretation F) x i =
        (x 0 - (i.val : F)) *
          shadowMultiplier (F := F) d 0 hd ⟨i.val, by
            have := lt_of_lt_of_le i.isLt hk
            simpa using this⟩ from
    this (2 ^ d) le_rfl c
  intro k
  induction k with
  | zero => intro _ i; exact Fin.elim0 i
  | succ k ih =>
    intro hk i
    rw [shadowLeafCircuit.go, Circuit.eval_append]
    refine Fin.lastCases ?_ ?_ i
    · have hadd : (Fin.last k : Fin (k + 1)) = Fin.natAdd k (0 : Fin 1) := by
        apply Fin.ext; simp
      rw [hadd, Fin.append_right, Circuit.eval_comp, scaleConstCircuit_eval,
        shiftConstCircuit_eval, mul_comm]
      rfl
    · intro j
      have hcast : j.castSucc = Fin.castAdd 1 j := rfl
      rw [hcast, Fin.append_left]
      exact ih (Nat.le_of_succ_le hk) j

private abbrev shadowPrefixSize (d : ℕ) : ℕ → ℕ
  | 0 => 2 ^ d
  | m + 1 => shadowPrefixSize d m + 2 ^ (d - (m + 1))

private theorem pow_le_shadowPrefixSize (d m : ℕ) :
    2 ^ (d - m) ≤ shadowPrefixSize d m := by
  cases m with
  | zero => simp [shadowPrefixSize]
  | succ m' => simp [shadowPrefixSize]

private def shadowLevelStepCircuit (F : Type*) [Field F] (d m : ℕ) (hm : m + 1 < d) :
    Circuit (arithSignature F) (shadowPrefixSize d m) (shadowPrefixSize d (m + 1)) :=
  (Circuit.wiring (arithSignature F) id).append
    (go (2 ^ (d - (m + 1))) le_rfl)
where
  go : (r : ℕ) → r ≤ 2 ^ (d - (m + 1)) → Circuit (arithSignature F) (shadowPrefixSize d m) r
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | r + 1, hr =>
      let prevStart : ℕ := shadowPrefixSize d m - 2 ^ (d - m)
      have h2r1 : prevStart + (2 * r + 1) < shadowPrefixSize d m := by
        have hlen := pow_le_shadowPrefixSize d m
        have hlt : 2 * r + 1 < 2 ^ (d - m) := two_mul_add_one_lt_pow_sub (Nat.le_of_lt hm) hr
        omega
      let wL : Fin (shadowPrefixSize d m) := ⟨prevStart + 2 * r, by omega⟩
      let wR : Fin (shadowPrefixSize d m) := ⟨prevStart + (2 * r + 1), h2r1⟩
      (go r (Nat.le_of_succ_le hr)).append
        ((scaleConstCircuit (shadowMultiplier (F := F) d (m + 1) hm ⟨r, hr⟩)).comp
          ((mulTwoCircuit F).mapInputs fun b => if b.val = 0 then wL else wR))

private def shadowTree1PrefixCircuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    (m : ℕ) → m < d → Circuit (arithSignature F) 1 (shadowPrefixSize d m)
  | 0, _ => shadowLeafCircuit F d hd
  | m + 1, hm =>
    (shadowLevelStepCircuit F d m hm).comp
      (shadowTree1PrefixCircuit F d hd m (Nat.lt_of_succ_lt hm))

private def shadowNodeWire (d : ℕ) : (m : ℕ) → (h : ℕ) → h ≤ m → Fin (2 ^ (d - h)) →
    Fin (shadowPrefixSize d m)
  | 0, 0, _, i => ⟨i.val, by simp [shadowPrefixSize]⟩
  | m + 1, h, hh, i =>
    if hlt : h ≤ m then
      Fin.castAdd (2 ^ (d - (m + 1))) (shadowNodeWire d m h hlt i)
    else
      have heq : h = m + 1 := by omega
      Fin.natAdd (shadowPrefixSize d m) ⟨i.val, by rw [← heq]; exact i.isLt⟩

private theorem shadowNodeWire_last (d m : ℕ) (i : Fin (2 ^ (d - m))) :
    (shadowNodeWire d m m le_rfl i).val = shadowPrefixSize d m - 2 ^ (d - m) + i.val := by
  cases m with
  | zero =>
    simp only [shadowNodeWire, shadowPrefixSize, Nat.sub_zero, Nat.sub_self, zero_add]
  | succ m =>
    have hnot : ¬ (m + 1 ≤ m) := by omega
    simp only [shadowNodeWire, hnot, ↓reduceDIte, Fin.val_natAdd, shadowPrefixSize,
      Nat.add_sub_cancel]

private theorem shadowLevelStepCircuit_go_eval {F : Type*} [Field F] (d m : ℕ) (hm : m + 1 < d)
    (r : ℕ) (hr : r ≤ 2 ^ (d - (m + 1))) (j : Fin r) (y : Fin (shadowPrefixSize d m) → F) :
    (shadowLevelStepCircuit.go F d m hm r hr).eval (arithInterpretation F) y j =
      y ⟨shadowPrefixSize d m - 2 ^ (d - m) + 2 * j.val, by
        have hlen := pow_le_shadowPrefixSize d m
        have := two_mul_lt_pow_sub (Nat.le_of_lt hm) (lt_of_lt_of_le j.isLt hr)
        omega⟩ *
      y ⟨shadowPrefixSize d m - 2 ^ (d - m) + (2 * j.val + 1), by
        have hlen := pow_le_shadowPrefixSize d m
        have := two_mul_add_one_lt_pow_sub (Nat.le_of_lt hm) (lt_of_lt_of_le j.isLt hr)
        omega⟩ *
      shadowMultiplier (F := F) d (m + 1) hm ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ihr =>
    rw [shadowLevelStepCircuit.go, Circuit.eval_append]
    refine Fin.lastCases ?_ ?_ j
    · have hadd : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by
        apply Fin.ext; simp
      rw [hadd, Fin.append_right, Circuit.eval_comp, scaleConstCircuit_eval,
        Circuit.eval_mapInputs, mulTwoCircuit_eval, mul_comm]
      rfl
    · intro j'
      have hcast : j'.castSucc = Fin.castAdd 1 j' := rfl
      rw [hcast, Fin.append_left]
      exact ihr (Nat.le_of_succ_le hr) j'

private theorem shadowTree1PrefixCircuit_eval {F : Type*} [Field F] (d : ℕ) (hd : 0 < d)
    (x : Fin 1 → F) :
    ∀ (m : ℕ) (hm : m < d) (h : ℕ) (hh : h ≤ m) (i : Fin (2 ^ (d - h))),
      (shadowTree1PrefixCircuit F d hd m hm).eval (arithInterpretation F) x
          (shadowNodeWire d m h hh i) =
        shadowTree1Val d (x 0)
          ⟨⟨d - h, by omega⟩, ⟨i.val, i.isLt⟩⟩ (by dsimp only; omega) := by
  intro m
  induction m with
  | zero =>
    intro hm h hh i
    have h0 : h = 0 := by omega
    subst h0
    rw [shadowTree1PrefixCircuit]
    have hwire : shadowNodeWire d 0 0 hh i = ⟨i.val, by simp⟩ := rfl
    rw [hwire, shadowLeafCircuit_eval d hd x ⟨i.val, by simp⟩]
    congr 1
    apply TreeNode.ext_val
    · apply Fin.ext; simp [TreeNode.level_leaf]
    · simp [TreeNode.pos_val_leaf]
  | succ m ih =>
    intro hm h hh i
    rw [shadowTree1PrefixCircuit, Circuit.eval_comp, shadowLevelStepCircuit, Circuit.eval_append]
    by_cases hle : h ≤ m
    · simp only [shadowNodeWire, hle, ↓reduceDIte, Fin.append_left, Circuit.eval_wiring]
      exact ih (Nat.lt_of_succ_lt hm) h hle i
    · have heq : h = m + 1 := by omega
      subst heq
      simp only [shadowNodeWire, hle, ↓reduceDIte, Fin.append_right]
      rw [shadowLevelStepCircuit_go_eval d m hm (2 ^ (d - (m + 1))) le_rfl i]
      have hL_wire :
          (⟨shadowPrefixSize d m - 2 ^ (d - m) + 2 * i.val, by
            have hlen := pow_le_shadowPrefixSize d m
            have := two_mul_lt_pow_sub (Nat.le_of_lt hm) i.isLt
            omega⟩ : Fin (shadowPrefixSize d m)) =
          shadowNodeWire d m m le_rfl
            ⟨2 * i.val, two_mul_lt_pow_sub (Nat.le_of_lt hm) i.isLt⟩ :=
        Fin.ext (shadowNodeWire_last d m
          ⟨2 * i.val, two_mul_lt_pow_sub (Nat.le_of_lt hm) i.isLt⟩).symm
      have hR_wire :
          (⟨shadowPrefixSize d m - 2 ^ (d - m) + (2 * i.val + 1), by
            have hlen := pow_le_shadowPrefixSize d m
            have := two_mul_add_one_lt_pow_sub (Nat.le_of_lt hm) i.isLt
            omega⟩ : Fin (shadowPrefixSize d m)) =
          shadowNodeWire d m m le_rfl
            ⟨2 * i.val + 1, two_mul_add_one_lt_pow_sub (Nat.le_of_lt hm) i.isLt⟩ :=
        Fin.ext (shadowNodeWire_last d m
          ⟨2 * i.val + 1, two_mul_add_one_lt_pow_sub (Nat.le_of_lt hm) i.isLt⟩).symm
      rw [hL_wire, hR_wire, ih (Nat.lt_of_succ_lt hm) m le_rfl _,
        ih (Nat.lt_of_succ_lt hm) m le_rfl _]
      let u : TreeNode d := ⟨⟨d - (m + 1), by omega⟩, ⟨i.val, i.isLt⟩⟩
      have hu_pos : 0 < u.level.val := by dsimp only [u]; omega
      have hu_lt : u.level.val < d := by dsimp only [u]; omega
      rw [shadowTree1Val_internal d (x 0) u hu_pos hu_lt]
      have hL_node : u.leftChild hu_lt =
          ⟨⟨d - m, by omega⟩, ⟨2 * i.val, two_mul_lt_pow_sub (Nat.le_of_lt hm) i.isLt⟩⟩ := by
        apply TreeNode.ext_val
        · apply Fin.ext; rw [TreeNode.level_val_leftChild]; dsimp only [u]; omega
        · rw [TreeNode.pos_val_leftChild]
      have hR_node : u.rightChild hu_lt =
          ⟨⟨d - m, by omega⟩,
            ⟨2 * i.val + 1, two_mul_add_one_lt_pow_sub (Nat.le_of_lt hm) i.isLt⟩⟩ := by
        apply TreeNode.ext_val
        · apply Fin.ext; rw [TreeNode.level_val_rightChild]; dsimp only [u]; omega
        · rw [TreeNode.pos_val_rightChild]
      have hM_eq :
          shadowMultiplier (F := F) d (d - u.level.val) (by omega) ⟨u.pos.val, shadowPos_lt u⟩ =
          shadowMultiplier (F := F) d (m + 1) hm i :=
        shadowMultiplier_congr _ _ (by dsimp only [u]; omega) _ _ rfl
      rw [hM_eq]
      congr 1
      congr 1
      · congr 1; exact hL_node.symm
      · congr 1; exact hR_node.symm

/-- Explicit arithmetic circuit realizing Shadow-Tree Algorithm 1 (`main.tex:567, 795-809`):
builds the shadow-scaled product tree `shadowTree1PrefixCircuit` and computes each leaf's product
of `d` sibling wires via `prodTreeCircuit` (zero final `S[c]⁻¹` multiplication). -/
def shadowAlg1Circuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    Circuit (arithSignature F) 1 (2 ^ d) :=
  (go (2 ^ d) le_rfl).comp (shadowTree1PrefixCircuit F d hd (d - 1) (by omega))
where
  go : (r : ℕ) → r ≤ 2 ^ d →
      Circuit (arithSignature F) (shadowPrefixSize d (d - 1)) r
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | r + 1, hr =>
      let c : Fin (2 ^ d) := ⟨r, hr⟩
      (go r (Nat.le_of_succ_le hr)).append
        ((prodTreeCircuit F d).mapInputs fun k : Fin d =>
          shadowNodeWire d (d - 1) k.val (by omega)
            ⟨((leafPath c k).sibling (leafPath_level_pos c k)).pos.val,
              Nat.lt_of_lt_of_eq ((leafPath c k).sibling (leafPath_level_pos c k)).pos.isLt
                (congrArg (2 ^ ·) (by rw [TreeNode.level_sibling, leafPath_level_val]))⟩)

/-- `shadowAlg1Circuit` computes `shadowAlg1Eval d (x 0)` (and hence `lagrangePoly`) exactly for
all inputs `x : Fin 1 → F`. -/
theorem shadowAlg1Circuit_eval {F : Type*} [Field F] (d : ℕ) (hd : 0 < d)
    (x : Fin 1 → F) (c : Fin (2 ^ d)) :
    (shadowAlg1Circuit F d hd).eval (arithInterpretation F) x c = shadowAlg1Eval d (x 0) c := by
  rw [shadowAlg1Circuit, Circuit.eval_comp, shadowAlg1Eval, fin_foldl_mul_one]
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d) (j : Fin r) (y : Fin (shadowPrefixSize d (d - 1)) → F),
      (shadowAlg1Circuit.go F d hd r hr).eval (arithInterpretation F) y j =
        ∏ k : Fin d, y (shadowNodeWire d (d - 1) k.val (by omega)
          ⟨((leafPath ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ k).sibling
              (leafPath_level_pos ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ k)).pos.val,
            Nat.lt_of_lt_of_eq
              ((leafPath ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ k).sibling
                (leafPath_level_pos ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ k)).pos.isLt
              (congrArg (2 ^ ·) (by rw [TreeNode.level_sibling, leafPath_level_val]))⟩) by
    rw [this (2 ^ d) le_rfl c]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [shadowTree1PrefixCircuit_eval d hd x (d - 1) (by omega) k.val (by omega)]
    congr 1
    apply TreeNode.ext_val
    · apply Fin.ext
      dsimp only
      rw [TreeNode.level_sibling, leafPath_level_val]
    · simp only
  intro r
  induction r with
  | zero => intro _ j _; exact Fin.elim0 j
  | succ r ih =>
    intro hr j y
    rw [shadowAlg1Circuit.go, Circuit.eval_append]
    refine Fin.lastCases ?_ ?_ j
    · have hadd : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by
        apply Fin.ext; simp
      rw [hadd, Fin.append_right, Circuit.eval_mapInputs, prodTreeCircuit_eval]
      rfl
    · intro j'
      have hcast : j'.castSucc = Fin.castAdd 1 j' := rfl
      rw [hcast, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j' y

/-- Exact homomorphic evaluation of Shadow-Tree Algorithm 1 under any `ExactHE`: decrypting the
encrypted circuit output on `he.enc a` recovers `oneHot a`. -/
theorem shadowAlg1Circuit_exactHE {F C : Type*} [Field F] [CharZero F] [CommRing C]
    (he : ExactHE F C) (d : ℕ) (hd : 0 < d) (a : Fin (2 ^ d)) :
    he.dec ∘ (shadowAlg1Circuit F d hd).eval (arithInterpretationWith F he.enc)
        (fun _ => he.enc (a.val : F)) = oneHot a := by
  have hdec := he.dec_eval_circuit (shadowAlg1Circuit F d hd) (fun _ => (a.val : F))
  change he.dec ∘ (shadowAlg1Circuit F d hd).eval (arithInterpretationWith F he.enc)
      (fun _ => he.enc (a.val : F)) =
    (shadowAlg1Circuit F d hd).eval (arithInterpretation F) (fun _ => (a.val : F)) at hdec
  rw [hdec]
  funext c
  rw [shadowAlg1Circuit_eval, shadowAlg1Eval_eq_oneHot]

/-! ### Section A.4: Closed-Form Fast Evaluation, Figures 3–4, and Table 1 (`main.tex:741-842`) -/

private def phase2TStart (d l i : ℕ) : ℤ :=
  if i % 2 = 0 then ((i * 2 ^ l + 1 : ℕ) : ℤ)
  else (((i * 2 ^ l : ℕ) : ℤ) - ((2 ^ d : ℕ) : ℤ))

private theorem phase2T_eq_Ico (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) :
    phase2T d l hl i =
      Finset.Ico (phase2TStart d l i.val) (phase2TStart d l i.val + ((2 ^ l : ℕ) : ℤ)) := by
  rw [phase2T, phase1T, phase1S_eq_Icc_erase, phase1S_eq_Icc_erase]
  have hpow : 2 ^ l * 2 ^ (d - l) = 2 ^ d := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hl)]
  have hi_le : (i.val + 1) * 2 ^ l ≤ 2 ^ d :=
    calc (i.val + 1) * 2 ^ l ≤ 2 ^ (d - l) * 2 ^ l := Nat.mul_le_mul_right _ i.isLt
      _ = 2 ^ d := by rw [mul_comm, hpow]
  have hpow_pos : 0 < 2 ^ l := Nat.two_pow_pos l
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico,
    phase2TStart, natSibling]
  rcases Nat.even_or_odd i.val with ⟨p, hp⟩ | ⟨p, hp⟩
  · have hmod : i.val % 2 = 0 := by omega
    have hdiv : (i.val + 1) / 2 = p := by omega
    have hpow_even : 2 ^ (d - l) = 2 * 2 ^ (d - (l + 1)) := by
      have : d - l = d - (l + 1) + 1 := by omega
      rw [this, Nat.pow_succ, mul_comm]
    have hi2_le : (i.val + 2) * 2 ^ l ≤ 2 ^ d :=
      calc (i.val + 2) * 2 ^ l ≤ 2 ^ (d - l) * 2 ^ l :=
            Nat.mul_le_mul_right _ (by have := i.isLt; omega)
        _ = 2 ^ d := by rw [mul_comm, hpow]
    simp only [hmod, ↓reduceIte, hdiv]
    have h1 : (p + 1) * 2 ^ (l + 1) = (i.val + 2) * 2 ^ l := by
      rw [Nat.pow_succ, hp]; ring
    have h2 : p * 2 ^ (l + 1) = i.val * 2 ^ l := by
      rw [Nat.pow_succ, hp]; ring
    have h3 : (i.val + 1 + 1) * 2 ^ l = (i.val + 2) * 2 ^ l := by ring
    have h4 : (i.val + 1) * 2 ^ l = i.val * 2 ^ l + 2 ^ l := by ring
    omega
  · have hmod : ¬ (i.val % 2 = 0) := by omega
    have hdiv : (i.val - 1) / 2 = p := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    have h1 : (p + 1) * 2 ^ (l + 1) = (i.val + 1) * 2 ^ l := by
      rw [Nat.pow_succ, hp]; ring
    have h2 : p * 2 ^ (l + 1) = (i.val - 1) * 2 ^ l := by
      have : i.val - 1 = 2 * p := by omega
      rw [Nat.pow_succ, this]; ring
    have h3 : (i.val - 1 + 1) * 2 ^ l = i.val * 2 ^ l := by
      have : i.val - 1 + 1 = i.val := by omega
      rw [this]
    have h4 : (i.val + 1) * 2 ^ l = i.val * 2 ^ l + 2 ^ l := by ring
    omega

private def intRangeProd (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => intRangeProd a k * (a + (k : ℤ))

private theorem prod_Ico_eq_intRangeProd {R : Type*} [CommRing R] (a : ℤ) (k : ℕ) :
    ∏ u ∈ Finset.Ico a (a + (k : ℤ)), (u : R) = (intRangeProd a k : R) := by
  induction k with
  | zero => simp [intRangeProd]
  | succ k ih =>
    have hsplit : Finset.Ico a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext u
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : a + (k : ℤ) ∉ Finset.Ico a (a + (k : ℤ)) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit, Finset.prod_insert hnot, ih, intRangeProd, Int.cast_mul, mul_comm]

private theorem prod_phase2T_eq_intRangeProd {R : Type*} [CommRing R]
    (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) :
    ∏ u ∈ phase2T d l hl i, (u : R) = (intRangeProd (phase2TStart d l i.val) (2 ^ l) : R) := by
  rw [phase2T_eq_Ico d l hl i, prod_Ico_eq_intRangeProd]

private def shadowMultiplierRat (d : ℕ) : ℕ → ℕ → ℚ
  | 0, i => Rat.divInt 1 (intRangeProd (phase2TStart d 0 i) 1)
  | l + 1, i =>
    Rat.divInt
      (intRangeProd (phase2TStart d l (2 * i)) (2 ^ l) *
        intRangeProd (phase2TStart d l (2 * i + 1)) (2 ^ l))
      (intRangeProd (phase2TStart d (l + 1) i) (2 ^ (l + 1)))

private theorem shadowMultiplier_eq_rat (d l : ℕ) (hl : l < d) (i : Fin (2 ^ (d - l))) :
    shadowMultiplier (F := ℚ) d l hl i = shadowMultiplierRat d l i.val := by
  cases l with
  | zero =>
    rw [shadowMultiplier, shadowTargetScale, shadowMultiplierRat, prod_phase2T_eq_intRangeProd,
      Rat.divInt_eq_div]
    simp only [Int.cast_one, one_div, pow_zero]
  | succ l =>
    rw [shadowMultiplier, shadowMultiplierRat, prod_phase2T_eq_intRangeProd,
      prod_phase2T_eq_intRangeProd, prod_phase2T_eq_intRangeProd, Rat.divInt_eq_div, inv_div,
      Int.cast_mul]

/-- Exact verification of Figure 3 (`fig:phase1`, `main.tex:741-751`): every one of the 14 non-root
sets `phase1T 3 l _ i` for `n = 8` matches the TikZ tree in `main.tex:745-746`. -/
theorem example_fig3_phase1_n8 :
    phase1T 3 0 (by decide) ⟨0, by decide⟩ = {-7} ∧
    phase1T 3 0 (by decide) ⟨1, by decide⟩ = {1} ∧
    phase1T 3 0 (by decide) ⟨2, by decide⟩ = {-5} ∧
    phase1T 3 0 (by decide) ⟨3, by decide⟩ = {3} ∧
    phase1T 3 0 (by decide) ⟨4, by decide⟩ = {-3} ∧
    phase1T 3 0 (by decide) ⟨5, by decide⟩ = {5} ∧
    phase1T 3 0 (by decide) ⟨6, by decide⟩ = {-1} ∧
    phase1T 3 0 (by decide) ⟨7, by decide⟩ = {7} ∧
    phase1T 3 1 (by decide) ⟨0, by decide⟩ = {-6, -5} ∧
    phase1T 3 1 (by decide) ⟨1, by decide⟩ = {1, 2} ∧
    phase1T 3 1 (by decide) ⟨2, by decide⟩ = {-2, -1} ∧
    phase1T 3 1 (by decide) ⟨3, by decide⟩ = {5, 6} ∧
    phase1T 3 2 (by decide) ⟨0, by decide⟩ = {-4, -3, -2, -1} ∧
    phase1T 3 2 (by decide) ⟨1, by decide⟩ = {1, 2, 3, 4} := by
  decide

/-- Exact verification of Figure 4 (`fig:leaf8sc2`, `main.tex:797-809`): every one of the 14
non-root shadow multipliers `shadowMultiplier (F := ℚ) 3 l _ i` produced by Algorithm 3 for
`n = 8` (note that the rightmost leaf pair `[1/7, -1]` corrects the unswapped `[-1⁻¹, 7⁻¹]`
display typo in `main.tex:804`), plus exact red-path evaluation for leaf `c = 3`. -/
theorem example_fig4_shadow_n8 :
    shadowMultiplier (F := ℚ) 3 0 (by decide) ⟨0, by decide⟩ = 1 ∧
    shadowMultiplier (F := ℚ) 3 0 (by decide) ⟨1, by decide⟩ = -(1 / 7) ∧
    shadowMultiplier (F := ℚ) 3 0 (by decide) ⟨2, by decide⟩ = 1 / 3 ∧
    shadowMultiplier (F := ℚ) 3 0 (by decide) ⟨3, by decide⟩ = -(1 / 5) ∧
    shadowMultiplier (F := ℚ) 3 0 (by decide) ⟨4, by decide⟩ = 1 / 5 ∧
    shadowMultiplier (F := ℚ) 3 0 (by decide) ⟨5, by decide⟩ = -(1 / 3) ∧
    shadowMultiplier (F := ℚ) 3 0 (by decide) ⟨6, by decide⟩ = 1 / 7 ∧
    shadowMultiplier (F := ℚ) 3 0 (by decide) ⟨7, by decide⟩ = -1 ∧
    shadowMultiplier (F := ℚ) 3 1 (by decide) ⟨0, by decide⟩ = -(7 / 2) ∧
    shadowMultiplier (F := ℚ) 3 1 (by decide) ⟨1, by decide⟩ = -(1 / 2) ∧
    shadowMultiplier (F := ℚ) 3 1 (by decide) ⟨2, by decide⟩ = -(1 / 2) ∧
    shadowMultiplier (F := ℚ) 3 1 (by decide) ⟨3, by decide⟩ = -(7 / 2) ∧
    shadowMultiplier (F := ℚ) 3 2 (by decide) ⟨0, by decide⟩ = 5 / 2 ∧
    shadowMultiplier (F := ℚ) 3 2 (by decide) ⟨1, by decide⟩ = 5 / 2 ∧
    shadowAlg1Eval (F := ℚ) 3 (3 : ℚ) ⟨3, by decide⟩ = 1 := by
  simp_rw [shadowMultiplier_eq_rat]
  refine ⟨by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div],
    by norm_num [shadowMultiplierRat, intRangeProd, phase2TStart, Rat.divInt_eq_div], ?_⟩
  have h := congrFun (shadowAlg1Eval_eq_oneHot (F := ℚ) 3 ⟨3, by decide⟩) ⟨3, by decide⟩
  simpa only [oneHot_self, Nat.cast_ofNat] using h

/-- List of all positive rational shadow-tree multipliers for a tree of depth `d` (used in
Table 1, `main.tex:825-842`). -/
def shadowPositiveMultipliers (d : ℕ) : List ℚ :=
  (List.finRange d).flatMap fun l =>
    (List.finRange (2 ^ (d - l.val))).filterMap fun i =>
      let v := shadowMultiplier (F := ℚ) d l.val l.isLt i
      if 0 < v then some v else none

private def shadowPositiveMultipliersRat (d : ℕ) : List ℚ :=
  (List.finRange d).flatMap fun l =>
    (List.finRange (2 ^ (d - l.val))).filterMap fun i =>
      let v := shadowMultiplierRat d l.val i.val
      if 0 < v then some v else none

private theorem shadowPositiveMultipliers_eq_rat (d : ℕ) :
    shadowPositiveMultipliers d = shadowPositiveMultipliersRat d := by
  simp only [shadowPositiveMultipliers, shadowPositiveMultipliersRat, shadowMultiplier_eq_rat]

/-- Exact verification of Table 1 (`tab:bounds`, `main.tex:833-835`) for `log(n) = 2, 3, 4`:
* `log(n) = 2`: minimal positive multiplier `1/3 ≈ 0.333`, maximal `1`;
* `log(n) = 3`: minimal positive multiplier `1/7 ≈ 0.143`, maximal `5/2 = 2.5`;
* `log(n) = 4`: minimal positive multiplier `1/15 ≈ 0.067`, maximal `91/6 ≈ 15.17` (`15.2`). -/
theorem example_table1_bounds_d2_d3_d4 :
    (∀ v ∈ shadowPositiveMultipliers 2, (1 / 3 : ℚ) ≤ v ∧ v ≤ 1) ∧
      (1 / 3 : ℚ) ∈ shadowPositiveMultipliers 2 ∧ (1 : ℚ) ∈ shadowPositiveMultipliers 2 ∧
    (∀ v ∈ shadowPositiveMultipliers 3, (1 / 7 : ℚ) ≤ v ∧ v ≤ (5 / 2 : ℚ)) ∧
      (1 / 7 : ℚ) ∈ shadowPositiveMultipliers 3 ∧ (5 / 2 : ℚ) ∈ shadowPositiveMultipliers 3 ∧
    (∀ v ∈ shadowPositiveMultipliers 4, (1 / 15 : ℚ) ≤ v ∧ v ≤ (91 / 6 : ℚ)) ∧
      (1 / 15 : ℚ) ∈ shadowPositiveMultipliers 4 ∧ (91 / 6 : ℚ) ∈ shadowPositiveMultipliers 4 := by
  simp only [shadowPositiveMultipliers_eq_rat]
  have e13 : (1 / 3 : ℚ) = Rat.divInt 1 3 := by norm_num [Rat.divInt_eq_div]
  have e11 : (1 : ℚ) = Rat.divInt 1 1 := by norm_num [Rat.divInt_eq_div]
  have e17 : (1 / 7 : ℚ) = Rat.divInt 1 7 := by norm_num [Rat.divInt_eq_div]
  have e52 : (5 / 2 : ℚ) = Rat.divInt 5 2 := by norm_num [Rat.divInt_eq_div]
  have e115 : (1 / 15 : ℚ) = Rat.divInt 1 15 := by norm_num [Rat.divInt_eq_div]
  have e916 : (91 / 6 : ℚ) = Rat.divInt 91 6 := by norm_num [Rat.divInt_eq_div]
  rw [e13, e17, e52, e115, e916, e11]
  decide

end Papers.arxiv_2306_06739
