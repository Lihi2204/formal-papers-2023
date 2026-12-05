module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Løvbak, Frédéric Blondeel, Adam Lee,
   Lander Vanroye, Andreas Van Barel, Giovanni Samaey, "Reversible random number generation for
   adjoint Monte Carlo simulation of the heat equation", arXiv:2302.02778,
   https://arxiv.org/abs/2302.02778, DOI: https://doi.org/10.1007/978-3-031-59762-6_22. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.LinearCongruential
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.FinEnum
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversible Permuted Congruential Generators and Binary64 Uniformity

This module formalizes Sections 3.1, 3.2, and 3.3.0 of Emil Løvbak, Frédéric Blondeel, Adam Lee,
Lander Vanroye, Andreas Van Barel, and Giovanni Samaey, *Reversible random number generation for
adjoint Monte Carlo simulation of the heat equation* (`arXiv:2302.02778`).

## Main declarations

- `pcgStep`, `pcgPrev`, `pcgIter`, `pcgOutput`, `pcgEquiv`: PCG internal LCG state updates,
  exact backward reversal, bidirectional `ℤ`-indexed iteration, and arbitrary (possibly
  non-injective) 1-way output maps.
- `pcgIter_add`, `pcgIter_sub_add`, `pcgIter_reverse`, `pcgPrev_step`, `pcgStep_prev`,
  `pcgOutput_prev_step`, `pcgOrbit_sub_one_eq_prev_of_isFullPeriodLCG`: exact bidirectional
  state and output reversal without inverting the 1-way output function, plus wraparound vs.
  single-step inverse equivalence on full-period generators.
- `pcg64Modulus`, `pcg64Multiplier`, `pcg64Increment`, `pcg64_coprime`, `pcg64_fullPeriod`:
  standard 64-bit PCG parameters and their Hull--Dobell full-period certification.
- `erratum_pow_sub_two_ne_inv_eight`, `erratum_pcg64_pow_sub_two_ne_inv`,
  `unitOfCoprime_inv_two_pow`, `pcg64_inv_eq_pow`: composite-modulus counterexamples to
  $a^{-1} \equiv a^{m - 2} \pmod{m}$ and the repaired Euler-totient inverse formula
  $a^{-1} \equiv a^{2^{w - 1} - 1} \pmod{2^w}$.
- `uint64ToFloat64`, `isBinaryFloat_uint64ToFloat64`, `isFiniteBinaryFloat_uint64ToFloat64`,
  `card_fiber_uint64ToFloat64`, `prob_uint64ToFloat64_lt_dyadic`: exact 53-bit truncation
  `(x >> 11) * 2 ^ (-53)` into IEEE-754 `binary64` on `[0, 1)` with `2 ^ 11`-to-1 fibers.
- `infinite_binaryFloat_Ico`, `isEmpty_bitVec64_equiv_binaryFloat_Ico`,
  `binary64UnitIntervalEquiv`, `natCard_binary64UnitInterval`,
  `isEmpty_bitVec64_equiv_binary64UnitInterval`, `uniform_prob_eq_across_binades`,
  `no_uniform_preserving_bijection_binary64`: impossibility of any uniformity-preserving
  bijection between 64-bit integers (or any finite uniform space) and all finite IEEE-754
  `binary64` floats (`FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format`) in `[0, 1)`.

## Source correspondence

- Permuted congruential generator recursion and 1-way output function: Section 3.1, eq. (27)
  (`Loevbak.tex`, lines 294--305).
- Reversible LCG state update, wraparound cost, and precomputed inverse: Section 3.2, eq. (28)
  (`Loevbak.tex`, lines 306--317).
- Non-bijectivity of uniformity-preserving float64 maps and 53-bit conversion listing:
  Section 3.3.0, C++ listing (`Loevbak.tex`, lines 318--331).

## Formalization Notes

- Section 3.2 (`Loevbak.tex`, lines 314 and 316) writes $a^{-1} \equiv a^{m - 2} \pmod{m}$ for
  full-period LCGs (applied to composite $m = 2^{64}$). Fermat's formula holds for prime $m$,
  whereas for composite $m$ with $\gcd(a, m) = 1$ the Euler-totient inverse is
  $a^{-1} \equiv a^{\varphi(m) - 1} \pmod{m}$ (giving exponent $2^{63} - 1$ for $m = 2^{64}$);
  both `m = 8, a = 5` and the 64-bit PCG multiplier `6364136223846793005` modulo `2 ^ 64`
  refute $a^{m - 2} \equiv a^{-1} \pmod{m}$.
-/

public section

namespace Papers.arxiv_2302_02778

/-! ### PCG Architecture and Exact Bidirectional Reversal -/

section PCGReversal

/-- Forward state update of a permuted congruential generator with underlying LCG `(m, a, c)`. -/
def pcgStep (m a c : ℕ) (s : ZMod m) : ZMod m :=
  ZMod.lcgStep m a c s

/-- Unfolding identity for `pcgStep`. -/
theorem pcgStep_def (m a c : ℕ) :
    pcgStep m a c = ZMod.lcgStep m a c := by rfl

/-- Pointwise evaluation of `pcgStep`. -/
@[simp, grind =]
theorem pcgStep_apply (m a c : ℕ) (s : ZMod m) :
    pcgStep m a c s = ZMod.lcgStep m a c s := by rfl

/-- Exact backward state update of a PCG whose multiplier `a` is coprime to the modulus `m`. -/
def pcgPrev (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) : ZMod m :=
  ZMod.lcgPrev m a c ha s

/-- Unfolding identity for `pcgPrev`. -/
theorem pcgPrev_def (m a c : ℕ) (ha : Nat.Coprime a m) :
    pcgPrev m a c ha = ZMod.lcgPrev m a c ha := by rfl

/-- Pointwise evaluation of `pcgPrev`. -/
@[simp, grind =]
theorem pcgPrev_apply (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) :
    pcgPrev m a c ha s = ZMod.lcgPrev m a c ha s := by rfl

/-- Bidirectional `ℤ`-indexed iteration of a reversible PCG internal state. -/
def pcgIter (m a c : ℕ) (ha : Nat.Coprime a m) (k : ℤ) (s : ZMod m) : ZMod m :=
  ZMod.lcgIter m a c ha k s

/-- Unfolding identity for `pcgIter`. -/
theorem pcgIter_def (m a c : ℕ) (ha : Nat.Coprime a m) :
    pcgIter m a c ha = ZMod.lcgIter m a c ha := by rfl

/-- Pointwise evaluation of `pcgIter`. -/
@[simp, grind =]
theorem pcgIter_apply (m a c : ℕ) (ha : Nat.Coprime a m) (k : ℤ) (s : ZMod m) :
    pcgIter m a c ha k s = ZMod.lcgIter m a c ha k s := by rfl

/-- Application of a (possibly non-injective) 1-way output function `perm` to a PCG state. -/
def pcgOutput {Out : Type*} {m : ℕ} (perm : ZMod m → Out) (s : ZMod m) : Out :=
  perm s

/-- Unfolding identity for `pcgOutput`. -/
theorem pcgOutput_def {Out : Type*} {m : ℕ} (perm : ZMod m → Out) :
    pcgOutput perm = perm := by rfl

/-- Pointwise evaluation of `pcgOutput`. -/
@[simp, grind =]
theorem pcgOutput_apply {Out : Type*} {m : ℕ} (perm : ZMod m → Out) (s : ZMod m) :
    pcgOutput perm s = perm s := by rfl

/-- Bundled state-transition bijection `ZMod m ≃ ZMod m` of an invertible PCG. -/
def pcgEquiv (m a c : ℕ) (ha : Nat.Coprime a m) : ZMod m ≃ ZMod m :=
  ZMod.lcgEquiv m a c ha

/-- Unfolding identity for `pcgEquiv`. -/
theorem pcgEquiv_def (m a c : ℕ) (ha : Nat.Coprime a m) :
    pcgEquiv m a c ha = ZMod.lcgEquiv m a c ha := by rfl

/-- Forward evaluation of `pcgEquiv`. -/
@[simp, grind =]
theorem pcgEquiv_apply (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) :
    pcgEquiv m a c ha s = pcgStep m a c s := by rfl

/-- Inverse evaluation of `pcgEquiv`. -/
@[simp, grind =]
theorem pcgEquiv_symm_apply (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) :
    (pcgEquiv m a c ha).symm s = pcgPrev m a c ha s := by rfl

/-- Zero-step PCG state iteration leaves the internal state unchanged. -/
theorem pcgIter_zero (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) :
    pcgIter m a c ha 0 s = s := by
  simp

/-- Single forward step of `pcgIter` coincides with `pcgStep`. -/
theorem pcgIter_one (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) :
    pcgIter m a c ha 1 s = pcgStep m a c s := by
  simp [ZMod.lcgStep_apply]

/-- Single backward step of `pcgIter` coincides with `pcgPrev`. -/
theorem pcgIter_neg_one (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) :
    pcgIter m a c ha (-1) s = pcgPrev m a c ha s := by
  simp [ZMod.lcgPrev_apply]

/-- Nonnegative integer iteration of `pcgIter` coincides with `ZMod.lcgOrbit`. -/
theorem pcgIter_ofNat (m a c : ℕ) (ha : Nat.Coprime a m) (n : ℕ) (s : ZMod m) :
    pcgIter m a c ha (n : ℤ) s = ZMod.lcgOrbit m a c s n := by
  rw [pcgIter_apply, ZMod.lcgIter_ofNat]

/-- Additive `ℤ`-action composition law for `pcgIter`. -/
theorem pcgIter_add (m a c : ℕ) (ha : Nat.Coprime a m) (j k : ℤ) (s : ZMod m) :
    pcgIter m a c ha (j + k) s = pcgIter m a c ha j (pcgIter m a c ha k s) := by
  rw [pcgIter_apply, pcgIter_apply, pcgIter_apply, ZMod.lcgIter_add]

/-- Offset-difference cancellation law for bidirectional PCG iteration. -/
theorem pcgIter_sub_add (m a c : ℕ) (ha : Nat.Coprime a m) (j k : ℤ) (s : ZMod m) :
    pcgIter m a c ha (j - k) (pcgIter m a c ha k s) = pcgIter m a c ha j s := by
  rw [pcgIter_apply, pcgIter_apply, pcgIter_apply, ZMod.lcgIter_sub_add]

/-- Exact bidirectional reversal: stepping `k` steps forward and `-k` steps backward restores
the internal state `s`. -/
theorem pcgIter_reverse (m a c : ℕ) (ha : Nat.Coprime a m) (k : ℤ) (s : ZMod m) :
    pcgIter m a c ha (-k) (pcgIter m a c ha k s) = s := by
  have h := pcgIter_add m a c ha (-k) k s
  rw [neg_add_cancel, pcgIter_zero] at h
  exact h.symm

/-- `pcgPrev` is a left inverse to `pcgStep`. -/
theorem pcgPrev_step (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) :
    pcgPrev m a c ha (pcgStep m a c s) = s := by
  rw [pcgPrev_apply, pcgStep_apply, ZMod.lcgPrev_lcgStep]

/-- `pcgPrev` is a right inverse to `pcgStep`. -/
theorem pcgStep_prev (m a c : ℕ) (ha : Nat.Coprime a m) (s : ZMod m) :
    pcgStep m a c (pcgPrev m a c ha s) = s := by
  rw [pcgStep_apply, pcgPrev_apply, ZMod.lcgStep_lcgPrev]

/-- Output reversal without inverting the 1-way output function: applying `perm` after one
forward step and one backward step recovers `perm s` even when `perm` is non-injective. -/
theorem pcgOutput_prev_step {Out : Type*} {m : ℕ} (a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (s : ZMod m) :
    pcgOutput perm (pcgPrev m a c ha (pcgStep m a c s)) = pcgOutput perm s := by
  rw [pcgPrev_step]

/-- Multi-step output trajectory reversal from the terminal state `pcgIter m a c ha k s`, without
assuming injectivity of `perm`. -/
theorem pcgOutput_iter_reverse {Out : Type*} {m : ℕ} (a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (j k : ℤ) (s : ZMod m) :
    pcgOutput perm (pcgIter m a c ha (j - k) (pcgIter m a c ha k s)) =
      pcgOutput perm (pcgIter m a c ha j s) := by
  rw [pcgIter_sub_add]

/-- Concrete witness that a non-injective 1-way output projection still admits exact backward
output recovery via `pcgPrev`. -/
theorem pcg_noninjective_output_witness :
    ∃ (perm : ZMod 8 → ZMod 4),
      ¬ Function.Injective perm ∧
      ∀ s : ZMod 8,
        pcgOutput perm (pcgPrev 8 5 1 (by decide) (pcgStep 8 5 1 s)) = pcgOutput perm s := by
  refine ⟨ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4), ?_, fun s ↦ ?_⟩
  · intro hinj
    have h04 :
        ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (0 : ZMod 8) =
          ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (4 : ZMod 8) := by
      decide
    have hne : (0 : ZMod 8) ≠ 4 := by decide
    exact hne (hinj h04)
  · exact pcgOutput_prev_step 5 1 (by decide) _ s

/-- Wraparound equivalence for full-period LCGs (`1 ≤ m`): advancing `m - 1` forward steps from
`s` equals a single backward step `pcgPrev m a c ha s`. -/
theorem pcgOrbit_sub_one_eq_prev_of_isFullPeriodLCG {m a c : ℕ} (hm : 1 ≤ m)
    (hfull : ZMod.IsFullPeriodLCG m a c) (ha : Nat.Coprime a m) (s : ZMod m) :
    ZMod.lcgOrbit m a c s (m - 1) = pcgPrev m a c ha s := by
  rw [pcgPrev_apply]
  exact ZMod.lcgOrbit_sub_one_eq_lcgPrev_of_isFullPeriodLCG hm hfull ha s

/-- Standard 64-bit PCG modulus `m = 2 ^ 64`. -/
def pcg64Modulus : ℕ := 2 ^ 64

/-- Unfolding identity for `pcg64Modulus`. -/
theorem pcg64Modulus_def : pcg64Modulus = 2 ^ 64 := by rfl

/-- Standard 64-bit PCG multiplier `a = 6364136223846793005`. -/
def pcg64Multiplier : ℕ := 6364136223846793005

/-- Unfolding identity for `pcg64Multiplier`. -/
theorem pcg64Multiplier_def : pcg64Multiplier = 6364136223846793005 := by rfl

/-- Standard 64-bit PCG odd additive increment `c = 1`. -/
def pcg64Increment : ℕ := 1

/-- Unfolding identity for `pcg64Increment`. -/
theorem pcg64Increment_def : pcg64Increment = 1 := by rfl

/-- The standard 64-bit PCG parameters satisfy the Hull--Dobell full-period property. -/
theorem pcg64_fullPeriod :
    ZMod.IsFullPeriodLCG pcg64Modulus pcg64Multiplier pcg64Increment := by
  rw [pcg64Modulus_def, pcg64Multiplier_def, pcg64Increment_def]
  exact ZMod.isFullPeriodLCG_two_pow_64_pcg

/-- The standard 64-bit PCG multiplier is coprime to `2 ^ 64`. -/
theorem pcg64_coprime : Nat.Coprime pcg64Multiplier pcg64Modulus :=
  ZMod.coprime_mul_of_isFullPeriodLCG
    (by rw [pcg64Modulus_def]; exact Nat.one_le_two_pow) pcg64_fullPeriod

end PCGReversal

/-! ### Composite-Modulus Modular-Inverse Erratum -/

section CompositeInverseErratum

/-- Composite-modulus counterexample (`m = 8, a = 5`): `5 ^ (8 - 2) = 1 ≠ 5 = 5⁻¹` in `ZMod 8`. -/
theorem erratum_pow_sub_two_ne_inv_eight :
    (5 : ZMod 8) ^ (8 - 2) ≠
      ((ZMod.unitOfCoprime 5 (by decide) : (ZMod 8)ˣ)⁻¹ : ZMod 8) :=
  ZMod.pow_sub_two_ne_inv_eight

/-- 64-bit PCG counterexample to the Fermat inverse formula `a⁻¹ ≡ a ^ (m - 2) (mod m)`:
modulo `2 ^ 64`, `6364136223846793005 ^ (2 ^ 64 - 2)` is congruent to `1 (mod 8)`, whereas its
true inverse is congruent to `5 (mod 8)`. -/
theorem erratum_pcg64_pow_sub_two_ne_inv :
    (pcg64Multiplier : ZMod pcg64Modulus) ^ (pcg64Modulus - 2) ≠
      ((ZMod.unitOfCoprime pcg64Multiplier pcg64_coprime : (ZMod pcg64Modulus)ˣ)⁻¹ :
        ZMod pcg64Modulus) := by
  intro heq
  have h8dvd : 8 ∣ pcg64Modulus := by
    rw [pcg64Modulus_def, show (8 : ℕ) = 2 ^ 3 by decide]
    exact Nat.pow_dvd_pow 2 (by decide)
  let φ : ZMod pcg64Modulus →+* ZMod 8 := ZMod.castHom h8dvd (ZMod 8)
  have ha8 : φ (pcg64Multiplier : ZMod pcg64Modulus) = (5 : ZMod 8) := by
    rw [map_natCast, pcg64Multiplier_def, ← ZMod.natCast_mod 6364136223846793005 8]
    decide
  have hsub_even : pcg64Modulus - 2 = 2 * (2 ^ 63 - 1) := by
    rw [pcg64Modulus_def, show 2 ^ 64 = 2 * 2 ^ 63 by rw [pow_succ']]
    have hpow : 1 ≤ 2 ^ 63 := Nat.one_le_two_pow
    omega
  have hlhs : φ ((pcg64Multiplier : ZMod pcg64Modulus) ^ (pcg64Modulus - 2)) = 1 := by
    rw [map_pow, ha8, hsub_even, pow_mul, show (5 : ZMod 8) ^ 2 = 1 by decide, one_pow]
  have hprod :
      ((ZMod.unitOfCoprime pcg64Multiplier pcg64_coprime : (ZMod pcg64Modulus)ˣ)⁻¹ :
          ZMod pcg64Modulus) *
        (pcg64Multiplier : ZMod pcg64Modulus) = 1 := by
    have h :
        (((ZMod.unitOfCoprime pcg64Multiplier pcg64_coprime : (ZMod pcg64Modulus)ˣ)⁻¹ *
            ZMod.unitOfCoprime pcg64Multiplier pcg64_coprime :
            (ZMod pcg64Modulus)ˣ) : ZMod pcg64Modulus) = 1 := by
      rw [inv_mul_cancel, Units.val_one]
    rwa [Units.val_mul, ZMod.coe_unitOfCoprime] at h
  have hφ_prod := congrArg φ hprod
  rw [map_mul, map_one, ← congrArg φ heq, hlhs, one_mul, ha8] at hφ_prod
  exact absurd hφ_prod (by decide)

/-- Repaired Euler-totient inverse formula for power-of-two moduli `m = 2 ^ w` (`1 ≤ w`):
`a⁻¹ = a ^ (2 ^ (w - 1) - 1)` in `ZMod (2 ^ w)`. -/
theorem unitOfCoprime_inv_two_pow {w a : ℕ} (hw : 1 ≤ w) (ha : Nat.Coprime a (2 ^ w)) :
    ((ZMod.unitOfCoprime a ha : (ZMod (2 ^ w))ˣ)⁻¹ : ZMod (2 ^ w)) =
      (a : ZMod (2 ^ w)) ^ (2 ^ (w - 1) - 1) := by
  rw [ZMod.unitOfCoprime_inv_eq_pow_totient_sub_one Nat.one_le_two_pow ha,
    Nat.totient_prime_pow Nat.prime_two hw, show 2 - 1 = 1 by decide, mul_one]

/-- Exact modular inverse exponent `2 ^ 63 - 1` for the standard 64-bit PCG multiplier. -/
theorem pcg64_inv_eq_pow :
    ((ZMod.unitOfCoprime pcg64Multiplier pcg64_coprime : (ZMod pcg64Modulus)ˣ)⁻¹ :
        ZMod pcg64Modulus) =
      (pcg64Multiplier : ZMod pcg64Modulus) ^ (2 ^ 63 - 1) := by
  rw [ZMod.unitOfCoprime_inv_eq_pow_totient_sub_one
      (by rw [pcg64Modulus_def]; exact Nat.one_le_two_pow) pcg64_coprime,
    pcg64Modulus_def, Nat.totient_prime_pow Nat.prime_two (by decide),
    show 64 - 1 = 63 by decide, show 2 - 1 = 1 by decide, mul_one]

/-- Closed-form backward step for the standard 64-bit PCG using exponent `2 ^ 63 - 1`. -/
theorem pcgPrev_pcg64_eq_pow (s : ZMod pcg64Modulus) :
    pcgPrev pcg64Modulus pcg64Multiplier pcg64Increment pcg64_coprime s =
      (pcg64Multiplier : ZMod pcg64Modulus) ^ (2 ^ 63 - 1) *
        (s - (pcg64Increment : ZMod pcg64Modulus)) := by
  rw [pcgPrev_apply, ZMod.lcgPrev_apply, pcg64_inv_eq_pow]

end CompositeInverseErratum

/-! ### 64-Bit Integer to 53-Bit IEEE-754 Binary64 Uniform Conversion -/

section Float64Conversion

/-- Pragmatic 53-bit uniform `[0, 1)` conversion `(x >> 11) * 2 ^ (-53)` from Section 3.3.0
(`Loevbak.tex`, lines 323--326). -/
noncomputable def uint64ToFloat64 (x : BitVec 64) : ℝ :=
  ((x.toNat / 2 ^ 11 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ)

/-- Unfolding identity for `uint64ToFloat64`. -/
theorem uint64ToFloat64_def :
    uint64ToFloat64 =
      fun x : BitVec 64 ↦ ((x.toNat / 2 ^ 11 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by rfl

/-- Pointwise evaluation of `uint64ToFloat64`. -/
@[simp, grind =]
theorem uint64ToFloat64_apply (x : BitVec 64) :
    uint64ToFloat64 x = ((x.toNat / 2 ^ 11 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by rfl

/-- Bitwise right-shift formulation matching the C++ expression `(x >> 11) * 0x1.0p-53`. -/
theorem uint64ToFloat64_eq_ushiftRight (x : BitVec 64) :
    uint64ToFloat64 x = (((x >>> 11).toNat : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  rw [uint64ToFloat64_apply, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Every converted 64-bit integer is nonnegative. -/
theorem uint64ToFloat64_nonneg (x : BitVec 64) : 0 ≤ uint64ToFloat64 x := by
  rw [uint64ToFloat64_apply]
  positivity

/-- Every converted 64-bit integer is strictly less than `1`. -/
theorem uint64ToFloat64_lt_one (x : BitVec 64) : uint64ToFloat64 x < 1 := by
  rw [uint64ToFloat64_apply]
  have hx : x.toNat < 2 ^ 53 * 2 ^ 11 := by
    rw [← pow_add]
    exact x.isLt
  have hdiv : x.toNat / 2 ^ 11 < 2 ^ 53 := Nat.div_lt_of_lt_mul hx
  have hreal : ((x.toNat / 2 ^ 11 : ℕ) : ℝ) < (2 : ℝ) ^ (53 : ℤ) := by
    exact_mod_cast hdiv
  calc
    ((x.toNat / 2 ^ 11 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
        < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) :=
      mul_lt_mul_of_pos_right hreal (by positivity)
    _ = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]

/-- Every converted 64-bit integer lies in `[0, 1)`. -/
theorem uint64ToFloat64_mem_Ico (x : BitVec 64) : uint64ToFloat64 x ∈ Set.Ico 0 1 :=
  ⟨uint64ToFloat64_nonneg x, uint64ToFloat64_lt_one x⟩

private lemma isBinaryFloat_nat_mul_zpow_neg {p k : ℕ} (hp : 1 ≤ p)
    (hk1 : 1 ≤ k) (hkp : k < 2 ^ p) :
    FloatingPoint.IsBinaryFloat p ((k : ℝ) * (2 : ℝ) ^ (-(p : ℤ))) := by
  have hk0 : k ≠ 0 := by omega
  set l : ℕ := Nat.log 2 k
  have h2l_le : 2 ^ l ≤ k := Nat.pow_log_le_self 2 hk0
  have hlt_pow : k < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
  have hl_lt_p : l < p := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
    (lt_of_le_of_lt h2l_le hkp)
  set s : ℕ := p - 1 - l
  have hls : l + s = p - 1 := by omega
  set m : ℕ := k * 2 ^ s
  have hm_lo : 2 ^ (p - 1) ≤ m := by
    calc
      2 ^ (p - 1) = 2 ^ l * 2 ^ s := by rw [← pow_add, hls]
      _ ≤ k * 2 ^ s := Nat.mul_le_mul_right _ h2l_le
  have hm_hi : m < 2 ^ p := by
    calc
      m < 2 ^ (l + 1) * 2 ^ s := Nat.mul_lt_mul_of_pos_right hlt_pow (by positivity)
      _ = 2 ^ p := by rw [← pow_add, show l + 1 + s = p by omega]
  refine (FloatingPoint.isBinaryFloat_iff p _).mpr ?_
  refine Or.inr ⟨-(s : ℤ) - 1, (m : ℤ), by simpa using hm_lo, by simpa using hm_hi, ?_⟩
  have hval : ((m : ℤ) : ℝ) = (k : ℝ) * (2 : ℝ) ^ (s : ℤ) := by
    push_cast [m]
    rw [zpow_natCast]
  rw [hval, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  ring

/-- Every converted 64-bit integer is an exact IEEE-754 binary64 float (`p = 53`, zero
rounding). -/
theorem isBinaryFloat_uint64ToFloat64 (x : BitVec 64) :
    FloatingPoint.IsBinaryFloat 53 (uint64ToFloat64 x) := by
  rw [uint64ToFloat64_apply]
  set k : ℕ := x.toNat / 2 ^ 11
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0]
  · have hx : x.toNat < 2 ^ 53 * 2 ^ 11 := by
      rw [← pow_add]
      exact x.isLt
    have hkp : k < 2 ^ 53 := Nat.div_lt_of_lt_mul hx
    exact isBinaryFloat_nat_mul_zpow_neg (p := 53) (by decide) hkpos hkp

/-- Every converted 64-bit integer is a finite IEEE-754 `binary64` floating-point number. -/
theorem isFiniteBinaryFloat_uint64ToFloat64 (x : BitVec 64) :
    FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format (uint64ToFloat64 x) := by
  rw [uint64ToFloat64_apply]
  set k : ℕ := x.toNat / 2 ^ 11
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0]
  · have hx : x.toNat < 2 ^ 53 * 2 ^ 11 := by rw [← pow_add]; exact x.isLt
    have hkp : k < 2 ^ 53 := Nat.div_lt_of_lt_mul hx
    have hk0' : k ≠ 0 := by omega
    set l : ℕ := Nat.log 2 k
    have h2l_le : 2 ^ l ≤ k := Nat.pow_log_le_self 2 hk0'
    have hlt_pow : k < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    have hl_lt_53 : l < 53 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h2l_le hkp)
    set s : ℕ := 52 - l
    have hls : l + s = 52 := by omega
    set m : ℕ := k * 2 ^ s
    have hm_lo : 2 ^ 52 ≤ m := by
      calc
        2 ^ 52 = 2 ^ l * 2 ^ s := by rw [← pow_add, hls]
        _ ≤ k * 2 ^ s := Nat.mul_le_mul_right _ h2l_le
    have hm_hi : m < 2 ^ 53 := by
      calc
        m < 2 ^ (l + 1) * 2 ^ s := Nat.mul_lt_mul_of_pos_right hlt_pow (by positivity)
        _ = 2 ^ 53 := by rw [← pow_add, show l + 1 + s = 53 by omega]
    rw [FloatingPoint.isFiniteBinaryFloat_iff]
    refine Or.inr (Or.inl ⟨-(s : ℤ) - 1, (m : ℤ), ?_, ?_, ?_, ?_, ?_⟩)
    · rw [FloatingPoint.binary64Format_params.2.2.1]; omega
    · rw [FloatingPoint.binary64Format_params.2.2.2]; omega
    · rw [show FloatingPoint.binary64Format.fracBits = 52 from rfl]; simpa using hm_lo
    · rw [show FloatingPoint.binary64Format.fracBits = 52 from rfl]; simpa using hm_hi
    · have hval : ((m : ℤ) : ℝ) = (k : ℝ) * (2 : ℝ) ^ (s : ℤ) := by
        push_cast [m]; rw [zpow_natCast]
      rw [show FloatingPoint.binary64Format.fracBits = 52 from rfl, hval, mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; ring

/-- Explicit quotient-remainder equivalence decomposing `BitVec 64` into high 53 bits and low 11
discarded bits. -/
def bitVec64EquivProd : BitVec 64 ≃ Fin (2 ^ 53) × Fin (2 ^ 11) where
  toFun x :=
    (⟨x.toNat / 2 ^ 11,
      Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact x.isLt)⟩,
     ⟨x.toNat % 2 ^ 11, Nat.mod_lt _ (by positivity)⟩)
  invFun p := BitVec.ofNat 64 (2 ^ 11 * p.1.1 + p.2.1)
  left_inv x := BitVec.eq_of_toNat_eq <| by
    dsimp only
    rw [BitVec.toNat_ofNat, Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]
  right_inv p := by
    have hlt : 2 ^ 11 * p.1.1 + p.2.1 < 2 ^ 64 := by
      have h1 : p.1.1 + 1 ≤ 2 ^ 53 := p.1.2
      calc
        2 ^ 11 * p.1.1 + p.2.1 < 2 ^ 11 * p.1.1 + 2 ^ 11 := by
          exact Nat.add_lt_add_left p.2.2 _
        _ = 2 ^ 11 * (p.1.1 + 1) := by ring
        _ ≤ 2 ^ 11 * 2 ^ 53 := Nat.mul_le_mul_left _ h1
        _ = 2 ^ 64 := by rw [← pow_add]
    have htoNat : (BitVec.ofNat 64 (2 ^ 11 * p.1.1 + p.2.1)).toNat = 2 ^ 11 * p.1.1 + p.2.1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    ext
    · dsimp only
      rw [htoNat, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only
      rw [htoNat, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]

/-- Forward evaluation of the high 53 bits under `bitVec64EquivProd`. -/
@[simp, grind =]
theorem bitVec64EquivProd_apply_fst (x : BitVec 64) :
    (bitVec64EquivProd x).1.1 = x.toNat / 2 ^ 11 := by rfl

/-- Remainder projection of the low 11 bits under `bitVec64EquivProd`. -/
@[simp, grind =]
theorem bitVec64EquivProd_apply_snd (x : BitVec 64) :
    (bitVec64EquivProd x).2.1 = x.toNat % 2 ^ 11 := by rfl

private lemma uint64ToFloat64_eq_dyadic_iff (x : BitVec 64) (k : Fin (2 ^ 53)) :
    uint64ToFloat64 x = (k.1 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ↔
      (bitVec64EquivProd x).1 = k := by
  rw [uint64ToFloat64_apply]
  have h2pos : (2 : ℝ) ^ (-53 : ℤ) ≠ 0 := by positivity
  constructor
  · intro h
    have hcast : ((x.toNat / 2 ^ 11 : ℕ) : ℝ) = (k.1 : ℝ) := mul_right_cancel₀ h2pos h
    exact Fin.ext (Nat.cast_inj.mp hcast)
  · intro h
    have hnat : x.toNat / 2 ^ 11 = k.1 := by
      simpa only [bitVec64EquivProd_apply_fst] using congrArg Fin.val h
    rw [hnat]

/-- Exact `2 ^ 11`-to-1 uniformity: every dyadic grid point `k * 2 ^ (-53)` (`k < 2 ^ 53`) is
hit by exactly `2 ^ 11` distinct 64-bit integers. -/
theorem card_fiber_uint64ToFloat64 (k : Fin (2 ^ 53))
    [Fintype {x : BitVec 64 // uint64ToFloat64 x = (k.1 : ℝ) * (2 : ℝ) ^ (-53 : ℤ)}] :
    Fintype.card {x : BitVec 64 // uint64ToFloat64 x = (k.1 : ℝ) * (2 : ℝ) ^ (-53 : ℤ)} =
      2 ^ 11 := by
  have e :
      {x : BitVec 64 // uint64ToFloat64 x = (k.1 : ℝ) * (2 : ℝ) ^ (-53 : ℤ)} ≃ Fin (2 ^ 11) :=
    { toFun := fun x ↦ (bitVec64EquivProd x.1).2
      invFun := fun r ↦ ⟨bitVec64EquivProd.symm (k, r),
        (uint64ToFloat64_eq_dyadic_iff _ k).mpr (by simp)⟩
      left_inv := fun x ↦ by
        ext1
        have hfst : (bitVec64EquivProd x.1).1 = k :=
          (uint64ToFloat64_eq_dyadic_iff x.1 k).mp x.2
        calc
          bitVec64EquivProd.symm (k, (bitVec64EquivProd x.1).2)
              = bitVec64EquivProd.symm (bitVec64EquivProd x.1) := by
            congr 1; exact Prod.ext hfst.symm rfl
          _ = x.1 := bitVec64EquivProd.symm_apply_apply x.1
      right_inv := fun r ↦ by simp }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma uint64ToFloat64_lt_dyadic_iff (x : BitVec 64) (m : ℕ) :
    uint64ToFloat64 x < (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ↔ x.toNat / 2 ^ 11 < m := by
  rw [uint64ToFloat64_apply, mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-53 : ℤ)),
    Nat.cast_lt]

/-- Exact uniform CDF on the 53-bit dyadic grid: for `m ≤ 2 ^ 53`, the fraction of `BitVec 64`
inputs mapping below `m * 2 ^ (-53)` equals `m * 2 ^ (-53)`. -/
theorem prob_uint64ToFloat64_lt_dyadic {m : ℕ} (hm : m ≤ 2 ^ 53)
    [Fintype {x : BitVec 64 // uint64ToFloat64 x < (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ)}] :
    (Fintype.card {x : BitVec 64 //
      uint64ToFloat64 x < (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ)} : ℝ) /
      (Fintype.card (BitVec 64) : ℝ) = (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  have e :
      {x : BitVec 64 // uint64ToFloat64 x < (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ)} ≃
        Fin m × Fin (2 ^ 11) :=
    { toFun := fun x ↦
        (⟨x.1.toNat / 2 ^ 11, (uint64ToFloat64_lt_dyadic_iff x.1 m).mp x.2⟩,
         (bitVec64EquivProd x.1).2)
      invFun := fun p ↦
        ⟨bitVec64EquivProd.symm (⟨p.1.1, lt_of_lt_of_le p.1.2 hm⟩, p.2),
         (uint64ToFloat64_lt_dyadic_iff _ m).mpr (by
           rw [← bitVec64EquivProd_apply_fst]
           simp only [Equiv.apply_symm_apply]
           exact p.1.2)⟩
      left_inv := fun x ↦ by
        ext1
        calc
          bitVec64EquivProd.symm
              (⟨x.1.toNat / 2 ^ 11, lt_of_lt_of_le
                ((uint64ToFloat64_lt_dyadic_iff x.1 m).mp x.2) hm⟩,
               (bitVec64EquivProd x.1).2)
              = bitVec64EquivProd.symm (bitVec64EquivProd x.1) := by congr 1
          _ = x.1 := bitVec64EquivProd.symm_apply_apply x.1
      right_inv := fun p ↦ Prod.ext
        (Fin.ext <| by
          dsimp only
          rw [← bitVec64EquivProd_apply_fst, Equiv.apply_symm_apply])
        (Fin.ext <| by
          dsimp only
          rw [Equiv.apply_symm_apply]) }
  have hcard_bv : Fintype.card (BitVec 64) = 2 ^ 53 * 2 ^ 11 := by
    rw [Fintype.card_congr bitVec64EquivProd, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hcard_sub :
      Fintype.card {x : BitVec 64 // uint64ToFloat64 x < (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ)} =
        m * 2 ^ 11 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcard_sub, hcard_bv]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h11 : (2 : ℝ) ^ 11 ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ h11, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
  rfl

end Float64Conversion

/-! ### Impossibility of Uniformity-Preserving Bijections onto Binary64 Floats -/

section UniformityImpossibility

/-- Unbounded-exponent IEEE-754 precision-53 floats in `[0, 1)` form an infinite set, since
`(2 : ℝ) ^ (-(n + 1 : ℤ))` yields infinitely many distinct elements in `[0, 1)`. -/
theorem infinite_binaryFloat_Ico :
    ({y : ℝ | y ∈ Set.Ico 0 1 ∧ FloatingPoint.IsBinaryFloat 53 y}).Infinite := by
  let f : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n + 1 : ℤ))
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hpow : (-(m + 1 : ℤ)) = -(n + 1 : ℤ) :=
      (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hmn
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun n ↦ ⟨⟨?_, ?_⟩, ?_⟩
  · positivity
  · exact zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  · exact FloatingPoint.isBinaryFloat_zpow_two (by decide) (-(n + 1 : ℤ))

/-- No bijection can exist between `BitVec 64` and the unbounded-exponent binary64 grid in
`[0, 1)`. -/
theorem isEmpty_bitVec64_equiv_binaryFloat_Ico :
    IsEmpty (BitVec 64 ≃ {y : ℝ | y ∈ Set.Ico 0 1 ∧ FloatingPoint.IsBinaryFloat 53 y}) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin : Finite {y : ℝ | y ∈ Set.Ico 0 1 ∧ FloatingPoint.IsBinaryFloat 53 y} :=
    Finite.of_equiv (BitVec 64) e
  have hinf : Infinite {y : ℝ | y ∈ Set.Ico 0 1 ∧ FloatingPoint.IsBinaryFloat 53 y} :=
    infinite_binaryFloat_Ico.to_subtype
  exact hinf.not_finite hfin

private lemma binary64_binade_bounds {e : ℤ} {m : ℕ}
    (hm_lo : 2 ^ 52 ≤ m) (hm_hi : m < 2 ^ 53) :
    (2 : ℝ) ^ e ≤ (m : ℝ) * (2 : ℝ) ^ (e - 52) ∧
      (m : ℝ) * (2 : ℝ) ^ (e - 52) < (2 : ℝ) ^ (e + 1) := by
  have hm_lo_r : (2 : ℝ) ^ (52 : ℤ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
  have hm_hi_r : (m : ℝ) < (2 : ℝ) ^ (53 : ℤ) := by exact_mod_cast hm_hi
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (e - 52) := by positivity
  refine ⟨?_, ?_⟩
  · calc
      (2 : ℝ) ^ e = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (e - 52) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      _ ≤ (m : ℝ) * (2 : ℝ) ^ (e - 52) := mul_le_mul_of_nonneg_right hm_lo_r hpos.le
  · calc
      (m : ℝ) * (2 : ℝ) ^ (e - 52)
          < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 52) := mul_lt_mul_of_pos_right hm_hi_r hpos
      _ = (2 : ℝ) ^ (e + 1) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma binadeExponent_binary64 {e : ℤ} {m : ℕ}
    (hm_lo : 2 ^ 52 ≤ m) (hm_hi : m < 2 ^ 53) :
    FloatingPoint.binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e - 52)) = e := by
  obtain ⟨hlo, hhi⟩ := binary64_binade_bounds hm_lo hm_hi
  have hy_pos : 0 < (m : ℝ) * (2 : ℝ) ^ (e - 52) := lt_of_lt_of_le (by positivity) hlo
  rw [FloatingPoint.binadeExponent_eq_iff hy_pos.ne', abs_of_pos hy_pos]
  exact ⟨hlo, hhi⟩

private lemma binary64_subnormal_lt {m : ℕ} (hm : m < 2 ^ 52) :
    (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) < (2 : ℝ) ^ (-1022 : ℤ) := by
  have hm_r : (m : ℝ) < (2 : ℝ) ^ (52 : ℤ) := by exact_mod_cast hm
  calc
    (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) < (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) :=
      mul_lt_mul_of_pos_right hm_r (by positivity)
    _ = (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1

private lemma binary64_unit_cases {y : ℝ}
    (hy : FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y)
    (hy_mem : y ∈ Set.Ico (0 : ℝ) 1) :
    (∃ m : ℕ, m < 2 ^ 52 ∧ y = (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) ∨
      (∃ (e : ℤ) (m : ℕ), -1022 ≤ e ∧ e ≤ -1 ∧ 2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧
        y = (m : ℝ) * (2 : ℝ) ^ (e - 52)) := by
  rw [FloatingPoint.isFiniteBinaryFloat_iff] at hy
  have hmin : FloatingPoint.binary64Format.minNormalExponent = -1022 :=
    FloatingPoint.binary64Format_params.2.2.1
  have hfrac : FloatingPoint.binary64Format.fracBits = 52 := rfl
  rcases hy with rfl | ⟨e, m, he_lo, _, hm_lo, hm_hi, hy_eq⟩ | ⟨m, _, hm_hi, hy_eq⟩
  · exact Or.inl ⟨0, by positivity, by simp⟩
  · rw [hmin] at he_lo
    rw [hfrac] at hm_lo hm_hi hy_eq
    have hm_nonneg : 0 ≤ m := by
      by_contra hm_neg
      have hm_lt0 : (m : ℝ) < 0 := by exact_mod_cast (by omega : m < 0)
      have hy_neg : y < 0 := by
        rw [hy_eq]; exact mul_neg_of_neg_of_pos hm_lt0 (by positivity)
      exact absurd hy_mem.1 (not_le_of_gt hy_neg)
    have hm_cast : (m : ℝ) = (m.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm_nonneg]
    have hy_nat : y = (m.natAbs : ℝ) * (2 : ℝ) ^ (e - 52) := by
      rw [hy_eq, hm_cast]; norm_num
    obtain ⟨hlo, _⟩ := binary64_binade_bounds hm_lo hm_hi
    rw [← hy_nat] at hlo
    have hpow_lt : (2 : ℝ) ^ e < (2 : ℝ) ^ (0 : ℤ) := by
      calc
        (2 : ℝ) ^ e ≤ y := hlo
        _ < 1 := hy_mem.2
        _ = (2 : ℝ) ^ (0 : ℤ) := (zpow_zero 2).symm
    have he_lt : e < 0 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
    exact Or.inr ⟨e, m.natAbs, he_lo, by omega, hm_lo, hm_hi, hy_nat⟩
  · rw [hfrac] at hm_hi
    rw [hmin, hfrac] at hy_eq
    have hy_eq' : y = (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
      simpa [show (-1022 : ℤ) - 52 = -1074 by norm_num] using hy_eq
    have hm_nonneg : 0 ≤ m := by
      by_contra hm_neg
      have hm_lt0 : (m : ℝ) < 0 := by exact_mod_cast (by omega : m < 0)
      have hy_neg : y < 0 := by
        rw [hy_eq']; exact mul_neg_of_neg_of_pos hm_lt0 (by positivity)
      exact absurd hy_mem.1 (not_le_of_gt hy_neg)
    have hm_cast : (m : ℝ) = (m.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm_nonneg]
    exact Or.inl ⟨m.natAbs, hm_hi, by rw [hy_eq', hm_cast]⟩

private lemma isFiniteBinaryFloat_subnormal_unit {m : ℕ} (hm : m < 2 ^ 52) :
    FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format
      ((m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) ∧
      (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) ∈ Set.Ico (0 : ℝ) 1 := by
  have hmem : (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, lt_trans (binary64_subnormal_lt hm) ?_⟩
    exact zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) (by decide)
  refine ⟨?_, hmem⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · rw [FloatingPoint.isFiniteBinaryFloat_iff]
    refine Or.inr (Or.inr ⟨(m : ℤ), by simpa using Nat.succ_le_of_lt hm_pos, ?_, ?_⟩)
    · rw [show FloatingPoint.binary64Format.fracBits = 52 from rfl]; simpa using hm
    · rw [FloatingPoint.binary64Format_params.2.2.1,
        show FloatingPoint.binary64Format.fracBits = 52 from rfl]
      push_cast; norm_num

private lemma isFiniteBinaryFloat_normal_unit {e : ℤ} {m : ℕ} (he_lo : -1022 ≤ e) (he_hi : e ≤ -1)
    (hm_lo : 2 ^ 52 ≤ m) (hm_hi : m < 2 ^ 53) :
    FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format
      ((m : ℝ) * (2 : ℝ) ^ (e - 52)) ∧
      (m : ℝ) * (2 : ℝ) ^ (e - 52) ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := binary64_binade_bounds hm_lo hm_hi
  refine ⟨?_, by positivity, lt_of_lt_of_le hhi
    (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))⟩
  rw [FloatingPoint.isFiniteBinaryFloat_iff]
  refine Or.inr (Or.inl ⟨e, (m : ℤ), ?_, ?_, ?_, ?_, ?_⟩)
  · rw [FloatingPoint.binary64Format_params.2.2.1]; exact he_lo
  · rw [FloatingPoint.binary64Format_params.2.2.2]; omega
  · rw [show FloatingPoint.binary64Format.fracBits = 52 from rfl]; simpa using hm_lo
  · rw [show FloatingPoint.binary64Format.fracBits = 52 from rfl]; simpa using hm_hi
  · rw [show FloatingPoint.binary64Format.fracBits = 52 from rfl]; norm_num

private lemma binary64_subnormal_floor_lt {y : ℝ}
    (hy : FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y)
    (hy_mem : y ∈ Set.Ico (0 : ℝ) 1) (hy_sub : y < (2 : ℝ) ^ (-1022 : ℤ)) :
    Nat.floor (y / (2 : ℝ) ^ (-1074 : ℤ)) < 2 ^ 52 := by
  rcases binary64_unit_cases hy hy_mem with
    ⟨m, hm_lt, rfl⟩ | ⟨e, m, he_lo, _, hm_lo, hm_hi, rfl⟩
  · rwa [mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast]
  · exfalso
    have hpow : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ e :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_lo
    linarith [(binary64_binade_bounds (e := e) hm_lo hm_hi).1]

private lemma binary64_normal_bounds {y : ℝ}
    (hy : FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y)
    (hy_mem : y ∈ Set.Ico (0 : ℝ) 1) (hy_norm : ¬ y < (2 : ℝ) ^ (-1022 : ℤ)) :
    (FloatingPoint.binadeExponent y + 1022).toNat + 1 < 1023 ∧
      Nat.floor (y / (2 : ℝ) ^ (FloatingPoint.binadeExponent y - 52)) - 2 ^ 52 < 2 ^ 52 := by
  rcases binary64_unit_cases hy hy_mem with
    ⟨m, hm_lt, rfl⟩ | ⟨e, m, he_lo, he_hi, hm_lo, hm_hi, rfl⟩
  · exact absurd (binary64_subnormal_lt hm_lt) hy_norm
  · have hexp : FloatingPoint.binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e - 52)) = e :=
      binadeExponent_binary64 hm_lo hm_hi
    rw [hexp, mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast]
    have h253 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [pow_succ', two_mul]
    exact ⟨by omega, by omega⟩

/-- Explicit bijection between all finite IEEE-754 `binary64` floating-point numbers in `[0, 1)`
(including `0`, the `2 ^ 52 - 1` positive subnormals in `(0, 2 ^ (-1022))`, and all `1022` normal
binades `-1022 ≤ e ≤ -1`) and `Fin 1023 × Fin (2 ^ 52)`. -/
noncomputable def binary64UnitIntervalEquiv :
    {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1} ≃ Fin 1023 × Fin (2 ^ 52) where
  toFun y :=
    if hy_sub : y.1 < (2 : ℝ) ^ (-1022 : ℤ) then
      (0, ⟨Nat.floor (y.1 / (2 : ℝ) ^ (-1074 : ℤ)),
        binary64_subnormal_floor_lt y.2.1 y.2.2 hy_sub⟩)
    else
      (⟨(FloatingPoint.binadeExponent y.1 + 1022).toNat + 1,
          (binary64_normal_bounds y.2.1 y.2.2 hy_sub).1⟩,
       ⟨Nat.floor (y.1 / (2 : ℝ) ^ (FloatingPoint.binadeExponent y.1 - 52)) - 2 ^ 52,
          (binary64_normal_bounds y.2.1 y.2.2 hy_sub).2⟩)
  invFun ij :=
    if hi : ij.1.1 = 0 then
      ⟨(ij.2.1 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ), isFiniteBinaryFloat_subnormal_unit ij.2.2⟩
    else
      ⟨((2 ^ 52 + ij.2.1 : ℕ) : ℝ) * (2 : ℝ) ^ ((ij.1.1 : ℤ) - 1023 - 52),
        isFiniteBinaryFloat_normal_unit (by omega) (by omega) (by omega)
          (by have hj : ij.2.1 < 2 ^ 52 := ij.2.2
              have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [pow_succ', two_mul]
              omega)⟩
  left_inv y := by
    ext1
    by_cases hy_sub : y.1 < (2 : ℝ) ^ (-1022 : ℤ)
    · rcases binary64_unit_cases y.2.1 y.2.2 with
        ⟨m, hm_lt, hy_eq⟩ | ⟨e, m, he_lo, _, hm_lo, hm_hi, hy_eq⟩
      · have hfloor : Nat.floor (y.1 / (2 : ℝ) ^ (-1074 : ℤ)) = m := by
          rw [hy_eq, mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast]
        dsimp only
        split_ifs with hzero
        · dsimp only; rw [hfloor, ← hy_eq]
        · exact absurd rfl hzero
      · exfalso
        have hpow : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ e :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_lo
        linarith [(binary64_binade_bounds (e := e) hm_lo hm_hi).1, hy_eq]
    · rcases binary64_unit_cases y.2.1 y.2.2 with
        ⟨m, hm_lt, hy_eq⟩ | ⟨e, m, he_lo, he_hi, hm_lo, hm_hi, hy_eq⟩
      · exact absurd (by rw [hy_eq]; exact binary64_subnormal_lt hm_lt) hy_sub
      · have hexp : FloatingPoint.binadeExponent y.1 = e := by
          rw [hy_eq]; exact binadeExponent_binary64 hm_lo hm_hi
        have hfloor : Nat.floor (y.1 / (2 : ℝ) ^ (FloatingPoint.binadeExponent y.1 - 52)) = m := by
          rw [hexp, hy_eq, mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast]
        have he_cast : (((e + 1022).toNat + 1 : ℕ) : ℤ) - 1023 = e := by omega
        have hm_add : 2 ^ 52 + (m - 2 ^ 52) = m := by omega
        dsimp only
        split_ifs with hzero
        · simp at hzero
        · dsimp only; rw [hfloor, hm_add, hexp, he_cast, ← hy_eq]
  right_inv ij := by
    rcases ij with ⟨i, j⟩
    by_cases hi : i.1 = 0
    · set val : ℝ := (j.1 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
      have hsub : val < (2 : ℝ) ^ (-1022 : ℤ) := binary64_subnormal_lt j.2
      dsimp only
      split_ifs
      ext <;> simp [hi]
    · have hm_lo : 2 ^ 52 ≤ 2 ^ 52 + j.1 := by omega
      have hm_hi : 2 ^ 52 + j.1 < 2 ^ 53 := by
        have hj : j.1 < 2 ^ 52 := j.2
        have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [pow_succ', two_mul]
        omega
      set e : ℤ := (i.1 : ℤ) - 1023
      have he_lo : -1022 ≤ e := by omega
      set val : ℝ := ((2 ^ 52 + j.1 : ℕ) : ℝ) * (2 : ℝ) ^ (e - 52)
      have hnorm : ¬ val < (2 : ℝ) ^ (-1022 : ℤ) := by
        have hpow : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ e :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_lo
        exact not_lt_of_ge (le_trans hpow (binary64_binade_bounds hm_lo hm_hi).1)
      have hexp : FloatingPoint.binadeExponent val = e := binadeExponent_binary64 hm_lo hm_hi
      have hfloor : Nat.floor (val / (2 : ℝ) ^ (FloatingPoint.binadeExponent val - 52)) =
          2 ^ 52 + j.1 := by
        rw [hexp, show val = ((2 ^ 52 + j.1 : ℕ) : ℝ) * (2 : ℝ) ^ (e - 52) from rfl,
          mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast]
      dsimp only
      split_ifs
      ext
      · dsimp only; rw [hexp]; dsimp only [e]; omega
      · dsimp only; rw [hfloor]; omega

/-- Exact cardinality of all finite IEEE-754 `binary64` floats in `[0, 1)`: `1023 * 2 ^ 52`. -/
theorem natCard_binary64UnitInterval :
    Nat.card {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1} = 1023 * 2 ^ 52 := by
  rw [Nat.card_congr binary64UnitIntervalEquiv, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Exact `Fintype` cardinality of all finite IEEE-754 `binary64` floats in `[0, 1)`. -/
theorem card_binary64UnitInterval :
    let _ : Fintype {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
        y ∈ Set.Ico (0 : ℝ) 1} :=
      Fintype.ofEquiv _ binary64UnitIntervalEquiv.symm
    Fintype.card {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1} = 1023 * 2 ^ 52 := by
  intro inst
  rw [← Nat.card_eq_fintype_card]
  exact natCard_binary64UnitInterval

/-- The finite IEEE-754 `binary64` grid in `[0, 1)` has strictly fewer than `2 ^ 64` elements. -/
theorem natCard_binary64UnitInterval_lt_two_pow_64 :
    Nat.card {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1} < 2 ^ 64 := by
  rw [natCard_binary64UnitInterval]
  calc
    1023 * 2 ^ 52 < 2 ^ 12 * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2 ^ 64 := by rw [← pow_add]

/-- The finite IEEE-754 `binary64` grid in `[0, 1)` does not have cardinality `2 ^ 64`. -/
theorem natCard_binary64UnitInterval_ne_two_pow_64 :
    Nat.card {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1} ≠ 2 ^ 64 :=
  natCard_binary64UnitInterval_lt_two_pow_64.ne

/-- No bijection exists between `BitVec 64` and the finite IEEE-754 `binary64` floats in
`[0, 1)`. -/
theorem isEmpty_bitVec64_equiv_binary64UnitInterval :
    IsEmpty (BitVec 64 ≃
      {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
        y ∈ Set.Ico (0 : ℝ) 1}) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α := BitVec 64), ← FinEnum.card_eq_fintypeCard,
    FinEnum.card_bitVec] at hcard
  exact natCard_binary64UnitInterval_ne_two_pow_64 hcard.symm

private lemma mem_binade_iff_binary64 {e : ℤ} (he_lo : -1022 ≤ e) (he_hi : e ≤ -1)
    {y : ℝ} (hy : FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y) :
    y ∈ Set.Ico ((2 : ℝ) ^ e) ((2 : ℝ) ^ (e + 1)) ↔
      ∃ m : ℕ, 2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ y = (m : ℝ) * (2 : ℝ) ^ (e - 52) := by
  constructor
  · rintro ⟨hy_lo, hy_hi⟩
    have hy_sub_le : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ e :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_lo
    have hy_unit : y ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨le_trans (by positivity) hy_lo, lt_of_lt_of_le hy_hi
        (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))⟩
    rcases binary64_unit_cases hy hy_unit with
      ⟨m, hm_lt, hy_eq⟩ | ⟨e', m, _, _, hm_lo, hm_hi, hy_eq⟩
    · exfalso; linarith [binary64_subnormal_lt hm_lt, hy_eq]
    · have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
      have hexp_y : FloatingPoint.binadeExponent y = e := by
        rw [FloatingPoint.binadeExponent_eq_iff hy_pos.ne', abs_of_pos hy_pos]
        exact ⟨hy_lo, hy_hi⟩
      have hexp_e' : FloatingPoint.binadeExponent y = e' := by
        rw [hy_eq]; exact binadeExponent_binary64 hm_lo hm_hi
      have hee' : e' = e := hexp_e'.symm.trans hexp_y
      subst hee'
      exact ⟨m, hm_lo, hm_hi, hy_eq⟩
  · rintro ⟨m, hm_lo, hm_hi, rfl⟩
    exact binary64_binade_bounds hm_lo hm_hi

/-- Explicit bijection between the finite IEEE-754 `binary64` floats in binade
`[2 ^ e, 2 ^ (e + 1))` (`-1022 ≤ e ≤ -1`) and `Fin (2 ^ 52)`. -/
noncomputable def binary64BinadeEquiv (e : ℤ) (he_lo : -1022 ≤ e) (he_hi : e ≤ -1) :
    {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico ((2 : ℝ) ^ e) ((2 : ℝ) ^ (e + 1))} ≃ Fin (2 ^ 52) where
  toFun y :=
    ⟨Nat.floor (y.1 / (2 : ℝ) ^ (e - 52)) - 2 ^ 52, by
      obtain ⟨m, hm_lo, hm_hi, hy_eq⟩ := (mem_binade_iff_binary64 he_lo he_hi y.2.1).mp y.2.2
      rw [hy_eq, mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast]
      have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [pow_succ', two_mul]
      omega⟩
  invFun j :=
    ⟨((2 ^ 52 + j.1 : ℕ) : ℝ) * (2 : ℝ) ^ (e - 52),
      (isFiniteBinaryFloat_normal_unit he_lo he_hi (by omega)
        (by have hj : j.1 < 2 ^ 52 := j.2
            have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [pow_succ', two_mul]
            omega)).1,
      binary64_binade_bounds (by omega)
        (by have hj : j.1 < 2 ^ 52 := j.2
            have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [pow_succ', two_mul]
            omega)⟩
  left_inv y := by
    ext1
    obtain ⟨m, hm_lo, hm_hi, hy_eq⟩ := (mem_binade_iff_binary64 he_lo he_hi y.2.1).mp y.2.2
    dsimp only
    rw [hy_eq, mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast,
      Nat.add_sub_cancel' hm_lo]
  right_inv j := by
    ext
    dsimp only
    rw [mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast, Nat.add_sub_cancel_left]

/-- Every normal `binary64` binade `[2 ^ e, 2 ^ (e + 1))` (`-1022 ≤ e ≤ -1`) contains exactly
`2 ^ 52` finite floating-point numbers. -/
theorem natCard_binary64_binade (e : ℤ) (he_lo : -1022 ≤ e) (he_hi : e ≤ -1) :
    Nat.card {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico ((2 : ℝ) ^ e) ((2 : ℝ) ^ (e + 1))} = 2 ^ 52 := by
  rw [Nat.card_congr (binary64BinadeEquiv e he_lo he_hi), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Exactly `2 ^ 52` finite IEEE-754 `binary64` floats lie in `[1 / 4, 1 / 2)`. -/
theorem natCard_binary64_quarter_half :
    Nat.card {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)} = 2 ^ 52 := by
  have h := natCard_binary64_binade (-2) (by decide) (by decide)
  rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num,
    show (2 : ℝ) ^ ((-2 : ℤ) + 1) = 1 / 2 by norm_num] at h
  exact h

/-- Exactly `2 ^ 52` finite IEEE-754 `binary64` floats lie in `[1 / 2, 1)`. -/
theorem natCard_binary64_half_one :
    Nat.card {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (1 / 2 : ℝ) 1} = 2 ^ 52 := by
  have h := natCard_binary64_binade (-1) (by decide) (by decide)
  rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num,
    show (2 : ℝ) ^ ((-1 : ℤ) + 1) = 1 by norm_num] at h
  exact h

private lemma natCard_preimage_Ico {N : ℕ}
    (f : Fin N ≃ {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1}) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    Nat.card {i : Fin N // (f i).1 ∈ Set.Ico a b} =
      Nat.card {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
        y ∈ Set.Ico a b} := by
  have e :
      {i : Fin N // (f i).1 ∈ Set.Ico a b} ≃
        {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
          y ∈ Set.Ico a b} :=
    { toFun := fun i ↦ ⟨(f i.1).1, (f i.1).2.1, i.2⟩
      invFun := fun y ↦
        ⟨f.symm ⟨y.1, y.2.1, ⟨le_trans ha y.2.2.1, lt_of_lt_of_le y.2.2.2 hb⟩⟩,
          by simpa using y.2.2⟩
      left_inv := fun i ↦ by ext1; simp
      right_inv := fun y ↦ by ext1; simp }
  exact Nat.card_congr e

/-- Under ANY bijection onto all finite IEEE-754 `binary64` floats in `[0, 1)`, the uniform
probability of `[1 / 4, 1 / 2)` equals that of `[1 / 2, 1)`, and both equal `1 / 1023`. -/
theorem uniform_prob_eq_across_binades {N : ℕ}
    (f : Fin N ≃ {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1}) :
    (Nat.card {i : Fin N // (f i).1 ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)} : ℝ) / (N : ℝ) =
      (Nat.card {i : Fin N // (f i).1 ∈ Set.Ico (1 / 2 : ℝ) 1} : ℝ) / (N : ℝ) ∧
    (Nat.card {i : Fin N // (f i).1 ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)} : ℝ) / (N : ℝ) =
      1 / 1023 := by
  have hN : N = 1023 * 2 ^ 52 := by
    have hcard := Nat.card_congr f
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, natCard_binary64UnitInterval] at hcard
    exact hcard
  rw [natCard_preimage_Ico f (by norm_num) (by norm_num),
    natCard_preimage_Ico f (by norm_num) (by norm_num),
    natCard_binary64_quarter_half, natCard_binary64_half_one, hN]
  refine ⟨rfl, ?_⟩
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h52 : (2 : ℝ) ^ 52 ≠ 0 := by positivity
  field_simp [h52]

/-- `Fintype.card` corollary of `uniform_prob_eq_across_binades` for any finite bijection onto
all finite IEEE-754 `binary64` floats in `[0, 1)`. -/
theorem uniform_prob_eq_across_binades_fintype {N : ℕ}
    (f : Fin N ≃ {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1})
    [Fintype {i : Fin N // (f i).1 ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)}]
    [Fintype {i : Fin N // (f i).1 ∈ Set.Ico (1 / 2 : ℝ) 1}] :
    (Fintype.card {i : Fin N // (f i).1 ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)} : ℝ) / (N : ℝ) =
      (Fintype.card {i : Fin N // (f i).1 ∈ Set.Ico (1 / 2 : ℝ) 1} : ℝ) / (N : ℝ) ∧
    (Fintype.card {i : Fin N // (f i).1 ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)} : ℝ) / (N : ℝ) =
      1 / 1023 := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact uniform_prob_eq_across_binades f

/-- Impossibility of a uniformity-preserving bijection from any finite uniform integer space
`Fin N` onto all finite IEEE-754 `binary64` floats in `[0, 1)`: because `[1 / 4, 1 / 2)` and
`[1 / 2, 1)` contain the same number `2 ^ 52` of floats while having unequal Lebesgue lengths
`1 / 4 ≠ 1 / 2`, no bijection can match the uniform interval measure `b - a`. -/
theorem no_uniform_preserving_bijection_binary64 {N : ℕ}
    (f : Fin N ≃ {y : ℝ // FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format y ∧
      y ∈ Set.Ico (0 : ℝ) 1}) :
    ¬ (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (Nat.card {i : Fin N // (f i).1 ∈ Set.Ico a b} : ℝ) / (N : ℝ) = b - a) := by
  intro hunif
  have h1 := hunif (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hunif (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  have heq := (uniform_prob_eq_across_binades f).1
  linarith

end UniformityImpossibility

end Papers.arxiv_2302_02778
