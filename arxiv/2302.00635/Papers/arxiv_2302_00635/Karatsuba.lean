module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergejs Kozlovičs, "Shared SAT Solvers and
   SAT Memory in Distributed Business Applications", arXiv:2302.00635,
   https://arxiv.org/abs/2302.00635, DOI: https://doi.org/10.1007/978-3-031-09850-5_14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Karatsuba
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Karatsuba Multiplication Identity, Two's-Complement `BitVec` Arithmetic, and Prime Uniqueness

Formalization of Section 5.1 and the two's-complement arithmetic underpinning Section 5.3 of
Sergejs Kozlovičs, *Shared SAT Solvers and SAT Memory in Distributed Business Applications*
(`arXiv:2302.00635`, `main.tex:225-294`).

## Formalization Note on Equation (1) (`main.tex:245`)

Equation (1) (, `main.tex:245`) literally prints the middle term as
`2^2 (U₁ - U₀)(V₀ - V₁)` instead of `2^n (U₁ - U₀)(V₀ - V₁)`. We prove `karatsuba_eq_literal_false`
exhibiting a concrete 2-bit counterexample (`n = 1`, `U₁ = 1`, `U₀ = 0`, `V₁ = 0`, `V₀ = 1`,
giving `u = 2`, `v = 1`, `u * v = 2 ≠ 4`), characterize its exact domain of validity in
`karatsuba_eq_literal_iff`, and prove the repaired identity `karatsuba_identity` with `2^n` for
all `n` and all integer halves.

## Main definitions

* `Papers.arxiv_2302_00635.karatsubaEqLiteral`: literal Equation (1) (`main.tex:245`).

## Main results

* `karatsuba_eq_literal_false`, `karatsuba_eq_literal_iff`: refutation and characterization of the
  literal exponent typo in Equation (1) (`main.tex:245`).
* `karatsuba_identity`, `bitvec_karatsuba_unsigned`: repaired Karatsuba identity over `ℤ` and exact
  `BitVec` unsigned Karatsuba decomposition using subtraction, negation, and inner-product sign
  handling (`main.tex:245, 269-270`).
* `bitvec_signed_mul_from_unsigned`, `toInt_signed_mul`: exact `2m`-bit two's-complement product
  from `m`-bit unsigned Karatsuba multiplication (`main.tex:266-272`).
* `bitvec_msb_eq_false_iff_toNat_lt`, `bitvec_toInt_eq_toNat_of_msb_false`,
  `bitvec_sub_msb_eq_false_iff`, `bitvec_exists_pos_bit_iff`: exact bit-level characterizations of
  non-negativity (`main.tex:291`), the symmetry-breaking constraint `u - v ≥ 0` (`main.tex:293`),
  and non-unit factor clauses `u > 1` (`main.tex:289`).
* `prime_factorization_unique_pair`: uniqueness of ordered factor pairs `(u, v)` of a semiprime
  `p * q` (`main.tex:227, 293`).
* `karatsuba_circuit_complexity_bound`: direct recall of
  `Cslib.Circuits.Boolean.complexity_mulBits_le_rpow` establishing the `O(w ^ log₂ 3)` Boolean
  circuit size bound (`main.tex:236`).
-/

public section

namespace Papers.arxiv_2302_00635

/-! ### Section 5.1: Equation (1) Counterexample and Repaired Karatsuba Identity -/

/-- Literal Equation (1) (, `main.tex:245`), which writes `2^2` in place of
`2^n` in the middle Karatsuba term. -/
def karatsubaEqLiteral (n : ℕ) (U₁ U₀ V₁ V₀ : ℤ) : Prop :=
  (2 ^ n * U₁ + U₀) * (2 ^ n * V₁ + V₀) =
    (2 ^ (2 * n) + 2 ^ n) * (U₁ * V₁) +
      2 ^ 2 * ((U₁ - U₀) * (V₀ - V₁)) +
      (2 ^ n + 1) * (U₀ * V₀)

/-- **Counterexample to literal Equation (1) (`main.tex:245`)**: for `n = 1` and valid 1-bit halves
`U₁ = 1, U₀ = 0, V₁ = 0, V₀ = 1` (`u = 2`, `v = 1`), the literal formula evaluates to `4 ≠ 2`. -/
theorem karatsuba_eq_literal_false :
    ∃ (n : ℕ) (U₁ U₀ V₁ V₀ : ℤ),
      0 < n ∧
      0 ≤ U₁ ∧ U₁ < 2 ^ n ∧
      0 ≤ U₀ ∧ U₀ < 2 ^ n ∧
      0 ≤ V₁ ∧ V₁ < 2 ^ n ∧
      0 ≤ V₀ ∧ V₀ < 2 ^ n ∧
      ¬ karatsubaEqLiteral n U₁ U₀ V₁ V₀ := by
  refine ⟨1, 1, 0, 0, 1, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, ?_⟩
  unfold karatsubaEqLiteral
  omega

/-- **Repaired Karatsuba identity (`main.tex:245` with `2^n` in place of `2^2`)**: holds for all
`n : ℕ` and all integer halves `U₁, U₀, V₁, V₀`. -/
theorem karatsuba_identity (n : ℕ) (U₁ U₀ V₁ V₀ : ℤ) :
    (2 ^ n * U₁ + U₀) * (2 ^ n * V₁ + V₀) =
      (2 ^ (2 * n) + 2 ^ n) * (U₁ * V₁) +
        2 ^ n * ((U₁ - U₀) * (V₀ - V₁)) +
        (2 ^ n + 1) * (U₀ * V₀) := by
  have hpow : (2 : ℤ) ^ (2 * n) = (2 ^ n) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hpow]
  ring

/-- Literal Equation (1) (`main.tex:245`) holds iff `n = 2` or one of the two half-differences
vanishes. -/
theorem karatsuba_eq_literal_iff (n : ℕ) (U₁ U₀ V₁ V₀ : ℤ) :
    karatsubaEqLiteral n U₁ U₀ V₁ V₀ ↔ n = 2 ∨ U₁ = U₀ ∨ V₀ = V₁ := by
  unfold karatsubaEqLiteral
  rw [karatsuba_identity n U₁ U₀ V₁ V₀]
  have hdiff :
      ((2 ^ (2 * n) + 2 ^ n) * (U₁ * V₁) + 2 ^ n * ((U₁ - U₀) * (V₀ - V₁)) +
          (2 ^ n + 1) * (U₀ * V₀) =
        (2 ^ (2 * n) + 2 ^ n) * (U₁ * V₁) + 2 ^ 2 * ((U₁ - U₀) * (V₀ - V₁)) +
          (2 ^ n + 1) * (U₀ * V₀)) ↔
        ((2 : ℤ) ^ n - 2 ^ 2) * ((U₁ - U₀) * (V₀ - V₁)) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hdiff, mul_eq_zero, mul_eq_zero]
  have hpow : ((2 : ℤ) ^ n - 2 ^ 2 = 0) ↔ n = 2 := by
    constructor
    · intro h
      have h1 : (2 : ℤ) ^ n = 2 ^ 2 := sub_eq_zero.mp h
      have h2 : (2 : ℕ) ^ n = 2 ^ 2 := by exact_mod_cast h1
      exact Nat.pow_right_injective (by omega : 1 < 2) h2
    · rintro rfl
      norm_num
  rw [hpow, sub_eq_zero, sub_eq_zero]

/-! ### Two's-Complement `BitVec` Arithmetic Lemmas (`main.tex:262-294`) -/

/-- A `BitVec m` has `msb = false` iff its unsigned value is `< 2 ^ (m - 1)` (`main.tex:291`). -/
theorem bitvec_msb_eq_false_iff_toNat_lt {m : ℕ} (u : BitVec m) :
    u.msb = false ↔ u.toNat < 2 ^ (m - 1) := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, not_le]

private theorem bitvec_msb_eq_false_iff_two_mul_lt {m : ℕ} (u : BitVec m) :
    u.msb = false ↔ 2 * u.toNat < 2 ^ m := by
  cases m with
  | zero =>
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    simp
  | succ k =>
    rw [bitvec_msb_eq_false_iff_toNat_lt]
    simp only [Nat.add_sub_cancel, pow_succ]
    omega

/-- A non-negative `BitVec m` (`u.msb = false`) has `u.toInt = u.toNat`. -/
theorem bitvec_toInt_eq_toNat_of_msb_false {m : ℕ} {u : BitVec m} (hu : u.msb = false) :
    u.toInt = (u.toNat : ℤ) := by
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left ((bitvec_msb_eq_false_iff_two_mul_lt u).mp hu)]

/-- General two's-complement formula relating `u.toInt` and `u.toNat` via `u.msb`. -/
theorem bitvec_toInt_eq_sub_msb {m : ℕ} (u : BitVec m) :
    u.toInt = (u.toNat : ℤ) - if u.msb then (2 ^ m : ℤ) else 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  cases h : u.msb with
  | false =>
    rw [ite_eq_left ((bitvec_msb_eq_false_iff_two_mul_lt u).mp h)]
    simp
  | true =>
    have hnot : ¬ (2 * u.toNat < 2 ^ m) := by
      intro hlt
      have hfalse := (bitvec_msb_eq_false_iff_two_mul_lt u).mpr hlt
      exact Bool.noConfusion (h.symm.trans hfalse)
    rw [ite_eq_right hnot]
    simp

/-- **Non-unit factor bit characterization (`main.tex:289`)**: for an `m`-bit integer `u`,
at least one bit above the LSB is `true` iff `2 ≤ u.toNat` (excluding both `0` and `1`). -/
theorem bitvec_exists_pos_bit_iff {m : ℕ} (u : BitVec m) :
    (∃ i : Fin m, 0 < i.val ∧ u.getLsbD i.val = true) ↔ 2 ≤ u.toNat := by
  constructor
  · rintro ⟨i, hi, hbit⟩
    have htest : u.toNat.testBit i.val = true := by
      rwa [BitVec.testBit_toNat]
    have hpow : 2 ^ i.val ≤ u.toNat := Nat.ge_two_pow_of_testBit htest
    have h2 : 2 ≤ 2 ^ i.val := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hi
      simpa using this
    omega
  · intro hge
    have hne : u.toNat / 2 ≠ 0 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hne
    have hbit : u.toNat.testBit (k + 1) = true := by
      rwa [Nat.testBit_succ]
    have hlt : k + 1 < m := by
      by_contra hge_m
      have hm_le : m ≤ k + 1 := by omega
      have hpow_le : 2 ^ m ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm_le
      have hu_lt : u.toNat < 2 ^ (k + 1) := lt_of_lt_of_le u.isLt hpow_le
      have hge_pow : 2 ^ (k + 1) ≤ u.toNat := Nat.ge_two_pow_of_testBit hbit
      omega
    exact ⟨⟨k + 1, hlt⟩, Nat.succ_pos k, by rwa [← BitVec.testBit_toNat]⟩

/-- **Symmetry-breaking constraint `u - v ≥ 0` in `m`-bit two's complement (`main.tex:293`)**:
for non-negative `m`-bit two's-complement integers `u, v` (`u.msb = false`, `v.msb = false`), the
sign bit of the `m`-bit difference `u - v` is `false` iff `v.toNat ≤ u.toNat`. -/
theorem bitvec_sub_msb_eq_false_iff {m : ℕ} (hm : 1 ≤ m) {u v : BitVec m}
    (hu : u.msb = false) (hv : v.msb = false) :
    (u - v).msb = false ↔ v.toNat ≤ u.toNat := by
  have hu_lt : u.toNat < 2 ^ (m - 1) := (bitvec_msb_eq_false_iff_toNat_lt u).mp hu
  have hv_lt : v.toNat < 2 ^ (m - 1) := (bitvec_msb_eq_false_iff_toNat_lt v).mp hv
  have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
    cases m with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [bitvec_msb_eq_false_iff_toNat_lt, BitVec.toNat_sub]
  by_cases hle : v.toNat ≤ u.toNat
  · have hmod : (2 ^ m - v.toNat + u.toNat) % 2 ^ m = u.toNat - v.toNat := by
      have heq : 2 ^ m - v.toNat + u.toNat = (u.toNat - v.toNat) + 2 ^ m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    constructor <;> intro _ <;> omega
  · have hmod : (2 ^ m - v.toNat + u.toNat) % 2 ^ m = 2 ^ m - v.toNat + u.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    constructor <;> intro _ <;> omega

/-- Comparing two `n`-bit unsigned numbers via `(n + 1)`-bit two's-complement subtraction:
the sign bit of `u.setWidth (n + 1) - v.setWidth (n + 1)` is `true` iff `u.toNat < v.toNat`
(`main.tex:269-270`). -/
theorem bitvec_sub_zeroExtend_msb_eq_true_iff {n : ℕ} (u v : BitVec n) :
    (u.setWidth (n + 1) - v.setWidth (n + 1)).msb = true ↔ u.toNat < v.toNat := by
  have hlt2n {x : BitVec n} : x.toNat < 2 ^ (n + 1) := by
    have hx := x.isLt
    have hle : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hu : (u.setWidth (n + 1)).msb = false := by
    rw [bitvec_msb_eq_false_iff_toNat_lt]
    simp only [Nat.add_sub_cancel, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt2n]
    exact u.isLt
  have hv : (v.setWidth (n + 1)).msb = false := by
    rw [bitvec_msb_eq_false_iff_toNat_lt]
    simp only [Nat.add_sub_cancel, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt2n]
    exact v.isLt
  have hiff := bitvec_sub_msb_eq_false_iff (by omega) hu hv
  have hun : (u.setWidth (n + 1)).toNat = u.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt2n]
  have hvn : (v.setWidth (n + 1)).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt2n]
  rw [hun, hvn] at hiff
  cases h : (u.setWidth (n + 1) - v.setWidth (n + 1)).msb <;> simp [h] at hiff ⊢ <;> omega

private theorem bitvec_toNat_split {n : ℕ} (u : BitVec (n + n)) :
    u.toNat = 2 ^ n * ((u >>> n).setWidth n).toNat + (u.setWidth n).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hdiv_lt : u.toNat / 2 ^ n < 2 ^ n := by
    have hlt : u.toNat < 2 ^ n * 2 ^ n := by
      simpa [pow_add] using u.isLt
    exact Nat.div_lt_of_lt_mul hlt
  rw [Nat.mod_eq_of_lt hdiv_lt]
  exact (Nat.div_add_mod u.toNat (2 ^ n)).symm

private theorem bitvec_ofInt_eq_of_toNat {w : ℕ} (x : BitVec w) :
    BitVec.ofInt w (x.toNat : ℤ) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt : x.toNat < 2 ^ w := x.isLt
  have : ((x.toNat : ℤ) % (2 ^ w : ℤ)).toNat = x.toNat := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
    exact Int.toNat_natCast x.toNat
  exact this

private theorem bitvec_ofInt_shiftLeft {w k : ℕ} (z : ℤ) :
    BitVec.ofInt w z <<< k = BitVec.ofInt w (2 ^ k * z) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  have hpos : (0 : ℤ) < (2 ^ w : ℤ) := by positivity
  have hnn : 0 ≤ z % (2 ^ w : ℤ) := Int.emod_nonneg z (ne_of_gt hpos)
  have hnn2 : 0 ≤ (2 ^ k : ℤ) * z % (2 ^ w : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Int.toNat_of_nonneg hnn, Int.toNat_of_nonneg hnn2, mul_comm (z % (2 ^ w : ℤ)),
    Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem bitvec_neg_sub {n : ℕ} (a b : BitVec n) : -(a - b) = b - a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_sub]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat = b.toNat
  · rw [h]
    have h1 : (2 ^ n - b.toNat + b.toNat) % 2 ^ n = 0 := by
      have : 2 ^ n - b.toNat + b.toNat = 2 ^ n := by omega
      rw [this, Nat.mod_self]
    rw [h1]
    simp
  · by_cases hlt : a.toNat < b.toNat
    · have h1 : (2 ^ n - b.toNat + a.toNat) % 2 ^ n = 2 ^ n - b.toNat + a.toNat :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (2 ^ n - a.toNat + b.toNat) % 2 ^ n = b.toNat - a.toNat := by
        have : 2 ^ n - a.toNat + b.toNat = (b.toNat - a.toNat) + 2 ^ n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      have h3 : 2 ^ n - (2 ^ n - b.toNat + a.toNat) = b.toNat - a.toNat := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]
    · have h1 : (2 ^ n - b.toNat + a.toNat) % 2 ^ n = a.toNat - b.toNat := by
        have : 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2 ^ n - a.toNat + b.toNat) % 2 ^ n = 2 ^ n - a.toNat + b.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have h3 : 2 ^ n - (a.toNat - b.toNat) = 2 ^ n - a.toNat + b.toNat := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]

/-- **Bit-vector Karatsuba unsigned multiplication identity (`main.tex:245, 269-270`)**:
splits `2n`-bit `u, v` into `n`-bit halves `(U₁, U₀)` and `(V₁, V₀)`, computes `|U₁ - U₀|` and
`|V₀ - V₁|` together with their signs via subtraction/negation, forms the three `n`-bit recursive
products `P₁ = U₁ V₁`, `P₀ = U₀ V₀`, `Pm = |U₁ - U₀| · |V₀ - V₁|`, and recombines them in
`BitVec (4n)` via the repaired Equation (1). -/
theorem bitvec_karatsuba_unsigned {n : ℕ} (u v : BitVec (n + n)) :
    let U₀ := u.setWidth n
    let U₁ := (u >>> n).setWidth n
    let V₀ := v.setWidth n
    let V₁ := (v >>> n).setWidth n
    let sU := (U₁.setWidth (n + 1) - U₀.setWidth (n + 1)).msb
    let sV := (V₀.setWidth (n + 1) - V₁.setWidth (n + 1)).msb
    let dU := U₁ - U₀
    let dV := V₀ - V₁
    let absU := if sU then -dU else dU
    let absV := if sV then -dV else dV
    let P₁ := U₁.setWidth (n + n) * V₁.setWidth (n + n)
    let P₀ := U₀.setWidth (n + n) * V₀.setWidth (n + n)
    let Pm := absU.setWidth (n + n) * absV.setWidth (n + n)
    let W := (n + n) + (n + n)
    let mid : BitVec W := if sU ^^ sV then -(Pm.setWidth W) else Pm.setWidth W
    u.setWidth W * v.setWidth W =
      (P₁.setWidth W <<< (n + n)) + (P₁.setWidth W <<< n) + (mid <<< n) +
        (P₀.setWidth W <<< n) + P₀.setWidth W := by
  intro U₀ U₁ V₀ V₁ sU sV dU dV absU absV P₁ P₀ Pm W mid
  have hW : n + n ≤ W := by omega
  have hnn : n ≤ n + n := by omega
  have hsU : sU = true ↔ U₁.toNat < U₀.toNat := bitvec_sub_zeroExtend_msb_eq_true_iff U₁ U₀
  have hsV : sV = true ↔ V₀.toNat < V₁.toNat := bitvec_sub_zeroExtend_msb_eq_true_iff V₀ V₁
  have habsU : (absU.toNat : ℤ) = if sU then (U₀.toNat : ℤ) - U₁.toNat else
      (U₁.toNat : ℤ) - U₀.toNat := by
    cases h : sU with
    | true =>
      have hlt : U₁.toNat < U₀.toNat := hsU.mp h
      simp only [absU, h, ↓reduceIte, dU]
      rw [bitvec_neg_sub, BitVec.toNat_sub]
      have hmod : (2 ^ n - U₁.toNat + U₀.toNat) % 2 ^ n = U₀.toNat - U₁.toNat := by
        have h1 : 2 ^ n - U₁.toNat + U₀.toNat = (U₀.toNat - U₁.toNat) + 2 ^ n := by
          have := U₀.isLt; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := U₀.isLt; omega)]
      rw [hmod]
      omega
    | false =>
      have hle : U₀.toNat ≤ U₁.toNat := by
        by_contra hlt
        exact Bool.noConfusion (h.symm.trans (hsU.mpr (by omega)))
      simp only [absU, h, Bool.false_eq_true, ↓reduceIte, dU]
      rw [BitVec.toNat_sub]
      have hmod : (2 ^ n - U₀.toNat + U₁.toNat) % 2 ^ n = U₁.toNat - U₀.toNat := by
        have h1 : 2 ^ n - U₀.toNat + U₁.toNat = (U₁.toNat - U₀.toNat) + 2 ^ n := by
          have := U₁.isLt; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := U₁.isLt; omega)]
      rw [hmod]
      omega
  have habsV : (absV.toNat : ℤ) = if sV then (V₁.toNat : ℤ) - V₀.toNat else
      (V₀.toNat : ℤ) - V₁.toNat := by
    cases h : sV with
    | true =>
      have hlt : V₀.toNat < V₁.toNat := hsV.mp h
      simp only [absV, h, ↓reduceIte, dV]
      rw [bitvec_neg_sub, BitVec.toNat_sub]
      have hmod : (2 ^ n - V₀.toNat + V₁.toNat) % 2 ^ n = V₁.toNat - V₀.toNat := by
        have h1 : 2 ^ n - V₀.toNat + V₁.toNat = (V₁.toNat - V₀.toNat) + 2 ^ n := by
          have := V₁.isLt; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := V₁.isLt; omega)]
      rw [hmod]
      omega
    | false =>
      have hle : V₁.toNat ≤ V₀.toNat := by
        by_contra hlt
        exact Bool.noConfusion (h.symm.trans (hsV.mpr (by omega)))
      simp only [absV, h, Bool.false_eq_true, ↓reduceIte, dV]
      rw [BitVec.toNat_sub]
      have hmod : (2 ^ n - V₁.toNat + V₀.toNat) % 2 ^ n = V₀.toNat - V₁.toNat := by
        have h1 : 2 ^ n - V₁.toNat + V₀.toNat = (V₀.toNat - V₁.toNat) + 2 ^ n := by
          have := V₀.isLt; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := V₀.isLt; omega)]
      rw [hmod]
      omega
  have hprod_toNat (a b : BitVec n) :
      (a.setWidth (n + n) * b.setWidth (n + n)).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have ha : a.toNat < 2 ^ (n + n) := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hnn)
    have hb : b.toNat < 2 ^ (n + n) := lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hnn)
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt]
    rw [pow_add]
    exact Nat.mul_lt_mul'' a.isLt b.isLt
  have hsetW_ofInt (x : BitVec (n + n)) : x.setWidth W = BitVec.ofInt W (x.toNat : ℤ) := by
    rw [← bitvec_ofInt_eq_of_toNat (x.setWidth W), BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hW))]
  have hP1 : P₁.setWidth W = BitVec.ofInt W ((U₁.toNat : ℤ) * V₁.toNat) := by
    rw [hsetW_ofInt, hprod_toNat, Nat.cast_mul]
  have hP0 : P₀.setWidth W = BitVec.ofInt W ((U₀.toNat : ℤ) * V₀.toNat) := by
    rw [hsetW_ofInt, hprod_toNat, Nat.cast_mul]
  have hPm : Pm.setWidth W = BitVec.ofInt W ((absU.toNat : ℤ) * absV.toNat) := by
    rw [hsetW_ofInt, hprod_toNat, Nat.cast_mul]
  have hmid : mid = BitVec.ofInt W (((U₁.toNat : ℤ) - U₀.toNat) * ((V₀.toNat : ℤ) - V₁.toNat)) := by
    dsimp only [mid]
    rw [hPm]
    cases hsU' : sU <;> cases hsV' : sV <;> simp only [hsU', hsV', habsU, habsV,
      Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true]
    · rw [← BitVec.ofInt_neg]; congr 1; ring
    · rw [← BitVec.ofInt_neg]; congr 1; ring
    · congr 1; ring
  have hu_eq : u.setWidth W = BitVec.ofInt W (2 ^ n * (U₁.toNat : ℤ) + U₀.toNat) := by
    rw [hsetW_ofInt, bitvec_toNat_split u]
    push_cast
    rfl
  have hv_eq : v.setWidth W = BitVec.ofInt W (2 ^ n * (V₁.toNat : ℤ) + V₀.toNat) := by
    rw [hsetW_ofInt, bitvec_toNat_split v]
    push_cast
    rfl
  rw [hu_eq, hv_eq, hP1, hP0, hmid, bitvec_ofInt_shiftLeft, bitvec_ofInt_shiftLeft,
    bitvec_ofInt_shiftLeft, bitvec_ofInt_shiftLeft, ← BitVec.ofInt_mul,
    ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 1
  have h2n : (2 : ℤ) ^ (n + n) = 2 ^ (2 * n) := by rw [two_mul]
  rw [h2n, karatsuba_identity n (U₁.toNat : ℤ) (U₀.toNat : ℤ) (V₁.toNat : ℤ) (V₀.toNat : ℤ)]
  ring

/-- **Two's-complement `2m`-bit signed product from `m`-bit unsigned product (`main.tex:266-272`)**:
for any `m`-bit two's-complement integers `u, v`, their `2m`-bit signed product equals their
unsigned product minus the MSB-gated shifts `(v <<< m)` and `(u <<< m)`. -/
theorem bitvec_signed_mul_from_unsigned {m : ℕ} (u v : BitVec m) :
    u.signExtend (m + m) * v.signExtend (m + m) =
      (u.setWidth (m + m) * v.setWidth (m + m)) -
        (if u.msb then v.setWidth (m + m) <<< m else 0) -
        (if v.msb then u.setWidth (m + m) <<< m else 0) := by
  cases m with
  | zero =>
    apply BitVec.eq_of_toNat_eq
    have h1 := (u.signExtend (0 + 0) * v.signExtend (0 + 0)).isLt
    have h2 := ((u.setWidth (0 + 0) * v.setWidth (0 + 0)) -
      (if u.msb then v.setWidth (0 + 0) <<< 0 else 0) -
      (if v.msb then u.setWidth (0 + 0) <<< 0 else 0)).isLt
    omega
  | succ k =>
  let m := k + 1
  have hle : m ≤ m + m := by omega
  have hse (x : BitVec m) : x.signExtend (m + m) = BitVec.ofInt (m + m) x.toInt := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, min_eq_right hle, BitVec.toInt_ofInt]
    have hx_lo : -(2 ^ k : ℤ) ≤ x.toInt := by simpa [m] using x.le_toInt
    have hx_hi : x.toInt < (2 ^ k : ℤ) := by simpa [m] using x.toInt_lt
    have hpow_le : (2 : ℤ) ^ k ≤ 2 ^ (k + m) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ k + m)
    have hpow_m : ((2 ^ m : ℕ) : ℤ) = 2 * 2 ^ k := by
      push_cast; simp [m, pow_succ, mul_comm]
    have hpow_2m : ((2 ^ (m + m) : ℕ) : ℤ) = 2 * 2 ^ (k + m) := by
      push_cast
      have heq : m + m = (k + m) + 1 := by omega
      rw [heq, pow_succ, mul_comm]
    have hx_bmod : x.toInt.bmod (2 ^ m) = x.toInt := by
      rw [Int.bmod_eq_of_le] <;> omega
    rw [hx_bmod, Int.bmod_eq_of_le] <;> omega
  have hze (x : BitVec m) : x.setWidth (m + m) = BitVec.ofInt (m + m) (x.toNat : ℤ) := by
    rw [← bitvec_ofInt_eq_of_toNat (x.setWidth (m + m)), BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hle))]
  have hcorr (b : Bool) (x : BitVec m) :
      (if b then x.setWidth (m + m) <<< m else (0 : BitVec (m + m))) =
        BitVec.ofInt (m + m) (if b then 2 ^ m * (x.toNat : ℤ) else 0) := by
    cases b with
    | false =>
      apply BitVec.eq_of_toNat_eq
      simp
    | true =>
      simp only [↓reduceIte]
      rw [hze x, bitvec_ofInt_shiftLeft]
  have hofInt_sub (a b : ℤ) :
      BitVec.ofInt (m + m) a - BitVec.ofInt (m + m) b = BitVec.ofInt (m + m) (a - b) := by
    rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← sub_eq_add_neg]
  rw [hse u, hse v, hcorr u.msb v, hcorr v.msb u, hze u, hze v,
    ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, hofInt_sub, hofInt_sub,
    bitvec_toInt_eq_sub_msb u, bitvec_toInt_eq_sub_msb v]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  congr 1
  have hpow : (2 : ℤ) ^ m * (2 ^ m) = 2 ^ (m + m) := (pow_add (2 : ℤ) m m).symm
  cases u.msb <;> cases v.msb
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    congr 1; dsimp only [m]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    congr 1; dsimp only [m]; ring
  · simp only [↓reduceIte]
    have hdiff : ((u.toNat : ℤ) - 2 ^ m) * ((v.toNat : ℤ) - 2 ^ m) =
        ((u.toNat : ℤ) * v.toNat - 2 ^ m * v.toNat - 2 ^ m * u.toNat) + 2 ^ (m + m) := by
      rw [← hpow]; dsimp only [m]; ring
    push_cast
    rw [hdiff, Int.add_emod_right]

/-- The `2m`-bit two's-complement product `u.signExtend (m + m) * v.signExtend (m + m)` represents
the exact integer product `u.toInt * v.toInt` without overflow for all `1 ≤ m` (`main.tex:267`). -/
theorem toInt_signed_mul {m : ℕ} (hm : 1 ≤ m) (u v : BitVec m) :
    (u.signExtend (m + m) * v.signExtend (m + m)).toInt = u.toInt * v.toInt := by
  have hle : m ≤ m + m := by omega
  have hu_lo : -(2 ^ (m - 1) : ℤ) ≤ u.toInt := u.le_toInt
  have hu_hi : u.toInt ≤ (2 ^ (m - 1) : ℤ) - 1 := by have := u.toInt_lt; omega
  have hv_lo : -(2 ^ (m - 1) : ℤ) ≤ v.toInt := v.le_toInt
  have hv_hi : v.toInt ≤ (2 ^ (m - 1) : ℤ) - 1 := by have := v.toInt_lt; omega
  have hlo : -(2 ^ (m + m - 1) : ℤ) ≤ u.toInt * v.toInt := by
    have h1 : (2 : ℤ) ^ (m - 1) * (2 ^ (m - 1)) = 2 ^ (m + m - 2) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (2 : ℤ) ^ (m + m - 2) ≤ 2 ^ (m + m - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
    nlinarith
  have hhi : u.toInt * v.toInt < (2 ^ (m + m - 1) : ℤ) := by
    by_cases hm1 : m = 1
    · subst hm1
      have hu1 : -(1 : ℤ) ≤ u.toInt := by simpa using hu_lo
      have hu2 : u.toInt ≤ 0 := by simpa using hu_hi
      have hv1 : -(1 : ℤ) ≤ v.toInt := by simpa using hv_lo
      have hv2 : v.toInt ≤ 0 := by simpa using hv_hi
      have h2 : (2 : ℤ) ^ (1 + 1 - 1) = 2 := by norm_num
      rw [h2]
      nlinarith
    · have hm2 : 2 ≤ m := by omega
      have h1 : (2 : ℤ) ^ (m - 1) * (2 ^ (m - 1)) = 2 ^ (m + m - 2) := by
        rw [← pow_add]; congr 1; omega
      have h2 : 2 * (2 : ℤ) ^ (m + m - 2) = 2 ^ (m + m - 1) := by
        have : m + m - 1 = (m + m - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      have hpos : (0 : ℤ) < 2 ^ (m + m - 2) := by positivity
      nlinarith
  have hbmod_self (x : BitVec m) : x.toInt.bmod (2 ^ m) = x.toInt := by
    have hx_lo := x.le_toInt
    have hx_hi := x.toInt_lt
    have hpow_m : ((2 ^ m : ℕ) : ℤ) = 2 * 2 ^ (m - 1) := by
      push_cast
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [Int.bmod_eq_of_le] <;> omega
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend, BitVec.toInt_signExtend,
    min_eq_right hle, hbmod_self u, hbmod_self v]
  have hpow_2m : ((2 ^ (m + m) : ℕ) : ℤ) = 2 * 2 ^ (m + m - 1) := by
    push_cast
    have : m + m = (m + m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  rw [Int.bmod_eq_of_le] <;> omega

/-! ### Prime Factorization Uniqueness (`main.tex:227, 293`) -/

/-- **Uniqueness of ordered nontrivial factorization of a semiprime (`main.tex:227, 293`)**:
if `p` and `q` are primes with `q ≤ p`, then the only pair `(u, v)` of integers with `2 ≤ v ≤ u`
and `u * v = p * q` is `(p, q)`. -/
theorem prime_factorization_unique_pair {p q u v : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p)
    (hv : 2 ≤ v) (hvu : v ≤ u) (hmul : u * v = p * q) :
    u = p ∧ v = q := by
  have hdvd : p ∣ u * v := ⟨q, hmul⟩
  rcases hp.dvd_mul.mp hdvd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k * v = q := by
      have h1 : p * (k * v) = p * q := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hvdvd : v ∣ q := ⟨k, by linarith⟩
    rcases (Nat.dvd_prime hq).mp hvdvd with hv1 | hvq
    · omega
    · subst hvq
      have hk1 : k = 1 := by
        have h1 : k * v = 1 * v := by linarith
        exact Nat.eq_of_mul_eq_mul_right hq.pos h1
      subst hk1
      exact ⟨by ring, rfl⟩
  · have hk : u * k = q := by
      have h1 : p * (u * k) = p * q := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hudvd : u ∣ q := ⟨k, by linarith⟩
    rcases (Nat.dvd_prime hq).mp hudvd with hu1 | huq
    · omega
    · subst huq
      have hk1 : k = 1 := by
        have h1 : u * k = u * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hq.pos h1
      subst hk1
      have hpeq : p = u := by omega
      subst hpeq
      exact ⟨rfl, by ring⟩

/-! ### Upstream Karatsuba Circuit Complexity Bridge (`main.tex:236`) -/

/-- Recall of the `O(w ^ log₂ 3)` Karatsuba Boolean circuit complexity bound from
`CslibFrontier.Computability.Circuit.Boolean.Karatsuba` (`main.tex:236`). -/
theorem karatsuba_circuit_complexity_bound (w : ℕ) :
    (Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.Boolean.mulBits w) : ℝ) ≤
      1257 * (w : ℝ) ^ Real.logb 2 3 + 1 :=
  Cslib.Circuits.Boolean.complexity_mulBits_le_rpow w

end Papers.arxiv_2302_00635

end
