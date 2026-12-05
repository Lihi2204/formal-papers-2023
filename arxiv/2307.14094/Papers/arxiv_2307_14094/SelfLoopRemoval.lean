module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayuka Matsumi, Naoki Nishida, Misaki
   Kojima, Donghoon Shin, "On Singleton Self-Loop Removal for Termination of LCTRSs with
   Bit-Vector Arithmetic", arXiv:2307.14094, https://arxiv.org/abs/2307.14094. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14094.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

/-!
# Singleton Self-Loop Removal DP Processor for BV-LCTRSs

This module formalizes Section 4 of Ayuka Matsumi, Naoki Nishida, Misaki Kojima, and Donghoon Shin,
*On Singleton Self-Loop Removal for Termination of LCTRSs with Bit-Vector Arithmetic*
(`arXiv:2307.14094`), including bit-vector cyclic-interval arithmetic, constraint preservation,
the literal and sharply repaired hypotheses for Theorems 3 and 4, and the singleton self-loop
removal processor `Proc_SSR` (Definition 1).

## Main definitions

- `bvStepConst`, `bvPow2`: the bit-vector step `#b c 1 0^a` and threshold `#b 0^{l-a-1} 1 0^a`.
- `SingletonRule`: a singleton DP rule `f#(x₁, ..., xₙ) → f#(t₁, ..., tₙ) [φ]` with pairwise
  distinct left-hand side variables.
- `SingletonRule.PreservesConstraint`: literal constraint preservation w.r.t. `Ī`
  (`main.tex:422-431`).
- `SingletonRule.LiteralTeiri2Hyp`, `SingletonRule.LiteralTeiri3Hyp`: literal conditions of
  Theorems 3 and 4 (`main.tex:497-562`, `main.tex:685-701`), refuted by counterexamples in
  `Counterexamples.lean`.
- `SingletonRule.RepairedTeiri2Hyp`, `SingletonRule.RepairedTeiri3Hyp`: sharply repaired
  conditions adding the minimal variable-scoping hypotheses.
- `procSSR`: the singleton self-loop removal processor `Proc_SSR`
  (Definition 1, `main.tex:717-721`).

## Main results

- `bitVec_step_hits_cyclic_interval`, `bitVec_odd_step_surjective`: modular bit-vector
  arithmetic showing that adding `#b c 1 0^a` visits every `2^a`-congruence class and therefore
  enters every cyclic interval `[U, V)` of unsigned width at least `2^a`.
- `theorem_teiri2_repaired`: chain-freeness under `RepairedTeiri2Hyp` (repaired Theorem 3).
- `theorem_teiri3_repaired` and `theorem_teiri3_repaired_no_extra_vars`: chain-freeness under
  `RepairedTeiri3Hyp` (repaired Theorem 4).
- `procSSR_isSound`: soundness of `procSSR` as a DP processor.
-/

public section

namespace Papers.arxiv_2307_14094

universe u v w

/-! ### Bit-Vector Modular Arithmetic and Cyclic Intervals -/

section BitVecArithmetic

/-- The `l`-bit bit-vector `#b c 1 0^a` for `a < l` and prefix `c : BitVec (l - a - 1)`, whose
unsigned value is `(2 * c.toNat + 1) * 2^a`. -/
def bvStepConst (l a : ℕ) (c : BitVec (l - a - 1)) : BitVec l :=
  BitVec.ofNat l ((2 * c.toNat + 1) * 2 ^ a)

/-- The `l`-bit threshold bit-vector `#b 0^{l-a-1} 1 0^a = 2^a` for `a < l`. -/
def bvPow2 (l a : ℕ) : BitVec l :=
  BitVec.ofNat l (2 ^ a)

/-- Unsigned value of `bvStepConst l a c` when `a < l`. -/
theorem bvStepConst_toNat {l a : ℕ} (ha : a < l) (c : BitVec (l - a - 1)) :
    (bvStepConst l a c).toNat = (2 * c.toNat + 1) * 2 ^ a := by
  unfold bvStepConst
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hc : c.toNat < 2 ^ (l - a - 1) := c.isLt
  have h1 : 2 * c.toNat + 1 < 2 ^ (l - a) := by
    have hpow : 2 ^ (l - a) = 2 * 2 ^ (l - a - 1) := by
      have hpos : l - a = (l - a - 1) + 1 := by omega
      conv_lhs => rw [hpos]
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  calc (2 * c.toNat + 1) * 2 ^ a
      < 2 ^ (l - a) * 2 ^ a := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos a)
    _ = 2 ^ ((l - a) + a) := (Nat.pow_add 2 (l - a) a).symm
    _ = 2 ^ l := by rw [Nat.sub_add_cancel (Nat.le_of_lt ha)]

/-- Unsigned value of `bvPow2 l a` when `a < l`. -/
theorem bvPow2_toNat {l a : ℕ} (ha : a < l) :
    (bvPow2 l a).toNat = 2 ^ a := by
  unfold bvPow2
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) ha)

/-- Bit-level confirmation that `bvStepConst l a c` has bit `false` below `a`, bit `true` at `a`,
and bit `c.getLsbD (k - a - 1)` above `a` (matching `#b c 1 0^a`). -/
theorem bvStepConst_getLsbD {l a : ℕ} (ha : a < l) (c : BitVec (l - a - 1)) {k : ℕ} (hk : k < l) :
    (bvStepConst l a c).getLsbD k =
      if k < a then false else if k = a then true else c.getLsbD (k - a - 1) := by
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
    bvStepConst_toNat ha c, Nat.mul_comm, Nat.testBit_two_pow_mul]
  split_ifs with hlt heq
  · have hge : ¬ a ≤ k := by omega
    simp only [hge, decide_false, Bool.false_and]
  · subst heq
    simp only [le_refl, decide_true, Bool.true_and, Nat.sub_self, Nat.testBit_zero]
    have hmod : (2 * c.toNat + 1) % 2 = 1 := by omega
    rw [hmod]
    rfl
  · have hle : a ≤ k := by omega
    have hsub : k - a = (k - a - 1) + 1 := by omega
    simp only [hle, decide_true, Bool.true_and]
    conv_lhs => rw [hsub]
    rw [Nat.testBit_succ]
    have hdiv : (2 * c.toNat + 1) / 2 = c.toNat := by omega
    rw [hdiv, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]

/-- Every odd natural number `2 * t + 1` has a multiplicative inverse modulo `2 ^ l`. -/
private theorem exists_mul_mod_two_pow_eq_one (t l : ℕ) :
    ∃ mInv : ℕ, ((2 * t + 1) * mInv) % 2 ^ l = 1 % 2 ^ l := by
  have hcop2 : Nat.Coprime (2 * t + 1) 2 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    rw [hmod]
    simp
  have hcop : Nat.Coprime (2 * t + 1) (2 ^ l) := Nat.Coprime.pow_right l hcop2
  have hbez := Nat.gcd_eq_gcd_ab (2 * t + 1) (2 ^ l)
  rw [hcop.gcd_eq_one] at hbez
  let aZ : ℤ := Nat.gcdA (2 * t + 1) (2 ^ l)
  let bZ : ℤ := Nat.gcdB (2 * t + 1) (2 ^ l)
  let M : ℤ := (2 ^ l : ℕ)
  have hMpos : 0 < M := Int.natCast_pos.mpr (Nat.two_pow_pos l)
  have hnonneg : 0 ≤ aZ % M := Int.emod_nonneg aZ (ne_of_gt hMpos)
  refine ⟨(aZ % M).toNat, ?_⟩
  have hcast : (((2 * t + 1) * (aZ % M).toNat) % 2 ^ l : ℕ) =
      (((2 * t + 1 : ℤ) * (aZ % M)) % M).toNat := by
    have h1 : (((2 * t + 1 : ℕ) * (aZ % M).toNat : ℕ) : ℤ) =
        (2 * t + 1 : ℤ) * (aZ % M) := by
      push_cast
      rw [Int.toNat_of_nonneg hnonneg]
    have h2 : ((((2 * t + 1) * (aZ % M).toNat) % 2 ^ l : ℕ) : ℤ) =
        ((2 * t + 1 : ℤ) * (aZ % M)) % M := by
      rw [← h1]
      exact Int.natCast_emod _ _
    omega
  rw [hcast]
  have hmodZ : ((2 * t + 1 : ℤ) * (aZ % M)) % M = (1 : ℤ) % M := by
    have h1 : ((2 * t + 1 : ℤ) * (aZ % M)) % M = ((2 * t + 1 : ℤ) * aZ) % M := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (2 * t + 1 : ℤ) * aZ = 1 + M * (-bZ) := by
      have h1' : (1 : ℤ) = (2 * t + 1 : ℤ) * aZ + M * bZ := by
        simpa [aZ, bZ, M] using hbez
      calc (2 * t + 1 : ℤ) * aZ
          = ((2 * t + 1 : ℤ) * aZ + M * bZ) + M * (-bZ) := by ring
        _ = 1 + M * (-bZ) := by rw [← h1']
    rw [h2, Int.add_mul_emod_self_left]
  rw [hmodZ]
  have h1 : ((1 % 2 ^ l : ℕ) : ℤ) = (1 : ℤ) % M := Int.natCast_emod 1 (2 ^ l)
  omega

/-- Every element in the same `2^a`-congruence class as `b₀` is reachable by adding a natural
multiple of `bvStepConst l a c`. -/
theorem bitVec_coset_reachable {l a : ℕ} (ha : a < l) (c : BitVec (l - a - 1))
    (b₀ target : BitVec l) (hcong : target.toNat % 2 ^ a = b₀.toNat % 2 ^ a) :
    ∃ k : ℕ, b₀ + BitVec.ofNat l k * bvStepConst l a c = target := by
  obtain ⟨mInv, hmInv⟩ := exists_mul_mod_two_pow_eq_one c.toNat l
  have hdvd : 2 ^ a ∣ 2 ^ l := Nat.pow_dvd_pow 2 (Nat.le_of_lt ha)
  have hdiff_dvd : 2 ^ a ∣ (target - b₀).toNat := by
    have hsub : (target - b₀).toNat = (target.toNat + (2 ^ l - b₀.toNat)) % 2 ^ l := by
      rw [BitVec.toNat_sub]
      congr 1
      omega
    rw [Nat.dvd_iff_mod_eq_zero, hsub, Nat.mod_mod_of_dvd _ hdvd]
    have hlt : b₀.toNat < 2 ^ l := b₀.isLt
    have hadd : target.toNat + (2 ^ l - b₀.toNat) + b₀.toNat = target.toNat + 2 ^ l := by omega
    obtain ⟨p, hp⟩ := hdvd
    have hmod_add : (target.toNat + (2 ^ l - b₀.toNat) + b₀.toNat) % 2 ^ a = b₀.toNat % 2 ^ a := by
      rw [hadd, hp, Nat.add_mul_mod_self_left, hcong]
    rw [Nat.add_mod] at hmod_add
    have hlt1 : (target.toNat + (2 ^ l - b₀.toNat)) % 2 ^ a < 2 ^ a :=
      Nat.mod_lt _ (Nat.two_pow_pos a)
    have hlt2 : b₀.toNat % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
    by_cases hsum : (target.toNat + (2 ^ l - b₀.toNat)) % 2 ^ a + b₀.toNat % 2 ^ a < 2 ^ a
    · rw [Nat.mod_eq_of_lt hsum] at hmod_add
      omega
    · have hmod2 : ((target.toNat + (2 ^ l - b₀.toNat)) % 2 ^ a + b₀.toNat % 2 ^ a) % 2 ^ a =
          (target.toNat + (2 ^ l - b₀.toNat)) % 2 ^ a + b₀.toNat % 2 ^ a - 2 ^ a := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        apply Nat.mod_eq_of_lt
        omega
      rw [hmod2] at hmod_add
      omega
  obtain ⟨q, hq⟩ := hdiff_dvd
  refine ⟨q * mInv, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bvStepConst_toNat ha c]
  have hprod : ((q * mInv) % 2 ^ l * ((2 * c.toNat + 1) * 2 ^ a)) % 2 ^ l =
      (target - b₀).toNat := by
    have hmeq1 : ((q * mInv) % 2 ^ l) * ((2 * c.toNat + 1) * 2 ^ a) ≡
        (q * mInv) * ((2 * c.toNat + 1) * 2 ^ a) [MOD 2 ^ l] :=
      (Nat.mod_modEq (q * mInv) (2 ^ l)).mul_right _
    have hmeq2 : (q * mInv) * ((2 * c.toNat + 1) * 2 ^ a) =
        ((2 * c.toNat + 1) * mInv) * (2 ^ a * q) := by ring
    have hmeq3 : ((2 * c.toNat + 1) * mInv) * (2 ^ a * q) ≡ 1 * (2 ^ a * q) [MOD 2 ^ l] :=
      Nat.ModEq.mul_right (2 ^ a * q) hmInv
    have hmeq : ((q * mInv) % 2 ^ l) * ((2 * c.toNat + 1) * 2 ^ a) ≡ 2 ^ a * q [MOD 2 ^ l] := by
      have h := hmeq1.trans (hmeq2 ▸ hmeq3)
      simpa only [one_mul] using h
    rw [Nat.ModEq] at hmeq
    rw [hmeq, ← hq, Nat.mod_eq_of_lt (target - b₀).isLt]
  rw [hprod]
  have hadd_sub : b₀ + (target - b₀) = target := by abel
  have hto := congrArg BitVec.toNat hadd_sub
  simpa only [BitVec.toNat_add] using hto

/-- **Cyclic-Interval Hitting Lemma**: For any `a < l`, `c : BitVec (l - a - 1)`, starting value
`b₀ : BitVec l`, and bounds `U, V : BitVec l` with `V - U ≥_U 2^a`, we have `U ≠ V`, and some
natural multiple of `bvStepConst l a c` added to `b₀` lands inside the cyclic interval `[U, V)`:
- if `U <_U V`, it lands in `{b | U ≤_U b ∧ b <_U V}`;
- if `V <_U U`, it lands in `{b | U ≤_U b ∨ b <_U V}`. -/
theorem bitVec_step_hits_cyclic_interval {l a : ℕ} (ha : a < l) (c : BitVec (l - a - 1))
    (b₀ U V : BitVec l) (hgap : BitVec.ule (bvPow2 l a) (V - U) = true) :
    U ≠ V ∧
    ∃ k : ℕ,
      let b := b₀ + BitVec.ofNat l k * bvStepConst l a c
      (BitVec.ult U V = true → BitVec.ule U b = true ∧ BitVec.ult b V = true) ∧
      (BitVec.ult V U = true → BitVec.ule U b = true ∨ BitVec.ult b V = true) := by
  have hgap_nat : 2 ^ a ≤ (V - U).toNat := by
    rw [BitVec.ule_eq_decide, decide_eq_true_eq, bvPow2_toNat ha] at hgap
    exact hgap
  have hne : U ≠ V := by
    intro hEq
    subst hEq
    have h0 : (U - U).toNat = 0 := by simp
    rw [h0] at hgap_nat
    have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  refine ⟨hne, ?_⟩
  let r : ℕ := (b₀.toNat + 2 ^ a - U.toNat % 2 ^ a) % 2 ^ a
  have hr_lt : r < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  let target : BitVec l := U + BitVec.ofNat l r
  have hcong : target.toNat % 2 ^ a = b₀.toNat % 2 ^ a := by
    have hdvd : 2 ^ a ∣ 2 ^ l := Nat.pow_dvd_pow 2 (Nat.le_of_lt ha)
    have hr_lt_l : r < 2 ^ l :=
      lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt ha))
    have htarget : target.toNat = (U.toNat + r) % 2 ^ l := by
      simp [target, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt_l]
    rw [htarget, Nat.mod_mod_of_dvd _ hdvd]
    have h1 : (U.toNat + r) % 2 ^ a =
        (U.toNat % 2 ^ a + (b₀.toNat + 2 ^ a - U.toNat % 2 ^ a)) % 2 ^ a := by
      calc (U.toNat + r) % 2 ^ a
          = (U.toNat % 2 ^ a + (b₀.toNat + 2 ^ a - U.toNat % 2 ^ a) % 2 ^ a) % 2 ^ a := by
            dsimp only [r]
            rw [Nat.add_mod, Nat.mod_mod]
        _ = ((U.toNat % 2 ^ a) % 2 ^ a +
              (b₀.toNat + 2 ^ a - U.toNat % 2 ^ a) % 2 ^ a) % 2 ^ a := by
            rw [Nat.mod_mod]
        _ = (U.toNat % 2 ^ a + (b₀.toNat + 2 ^ a - U.toNat % 2 ^ a)) % 2 ^ a :=
            (Nat.add_mod _ _ _).symm
    rw [h1]
    have hle : U.toNat % 2 ^ a ≤ b₀.toNat + 2 ^ a := by
      have := Nat.mod_lt U.toNat (Nat.two_pow_pos a)
      omega
    have hsum : U.toNat % 2 ^ a + (b₀.toNat + 2 ^ a - U.toNat % 2 ^ a) = b₀.toNat + 2 ^ a := by
      omega
    rw [hsum, Nat.add_mod_right]
  obtain ⟨k, hk⟩ := bitVec_coset_reachable ha c b₀ target hcong
  refine ⟨k, ?_, ?_⟩
  · intro hUV
    rw [hk]
    have hUV_nat : U.toNat < V.toNat := by
      rwa [BitVec.ult_eq_decide, decide_eq_true_eq] at hUV
    have hsub_nat : (V - U).toNat = V.toNat - U.toNat := by
      rw [BitVec.toNat_sub]
      have hV : V.toNat < 2 ^ l := V.isLt
      have : 2 ^ l - U.toNat + V.toNat = 2 ^ l + (V.toNat - U.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hr_lt_sub : r < V.toNat - U.toNat := by omega
    have htarget_nat : target.toNat = U.toNat + r := by
      have hr_lt_l : r < 2 ^ l :=
        lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt ha))
      simp only [target, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt_l]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, decide_eq_true_eq,
      htarget_nat]
    omega
  · intro hVU
    rw [hk]
    have hVU_nat : V.toNat < U.toNat := by
      rwa [BitVec.ult_eq_decide, decide_eq_true_eq] at hVU
    have hU_lt : U.toNat < 2 ^ l := U.isLt
    have hsub_nat : (V - U).toNat = 2 ^ l - U.toNat + V.toNat := by
      rw [BitVec.toNat_sub]
      exact Nat.mod_eq_of_lt (by omega)
    have hr_lt_sub : r < 2 ^ l - U.toNat + V.toNat := by omega
    have hr_lt_l : r < 2 ^ l :=
      lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt ha))
    by_cases hwrap : U.toNat + r < 2 ^ l
    · left
      have htarget_nat : target.toNat = U.toNat + r := by
        simp only [target, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt_l]
        exact Nat.mod_eq_of_lt hwrap
      rw [BitVec.ule_eq_decide, decide_eq_true_eq, htarget_nat]
      omega
    · right
      have htarget_nat : target.toNat = U.toNat + r - 2 ^ l := by
        simp only [target, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt_l]
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, htarget_nat]
      omega

/-- **Odd-Step Surjectivity Lemma**: For `1 ≤ l` and any `c : BitVec (l - 1)`, adding multiples
of the odd bit-vector `#b c 1 = bvStepConst l 0 c` visits every bit-vector in `BitVec l`. -/
theorem bitVec_odd_step_surjective {l : ℕ} (hl : 1 ≤ l) (c : BitVec (l - 1))
    (b₀ target : BitVec l) :
    ∃ k : ℕ, b₀ + BitVec.ofNat l k * bvStepConst l 0 c = target :=
  bitVec_coset_reachable (a := 0) (by omega) c b₀ target (by simp only [Nat.pow_zero, Nat.mod_one])

end BitVecArithmetic

/-! ### Sort-Cast Helpers for Dependent Theory Variables and Terms -/

section CastHelpers

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w}

/-- Cast a variable `x : Var s` to `TheoryVar Var ts` along an equality `hs : s = .theory ts`. -/
def castTheoryVar {s : SortExpr UserSort} {ts : TheorySort}
    (hs : s = .theory ts) (x : Var s) : Var (.theory ts) :=
  hs ▸ x

/-- Cast a term `t : Term Sig Var s` to `Term Sig Var (.theory ts)` along `hs : s = .theory ts`. -/
def castTheoryTerm {s : SortExpr UserSort} {ts : TheorySort}
    (hs : s = .theory ts) (t : Term Sig Var s) : Term Sig Var (.theory ts) :=
  hs ▸ t

/-- Casting a variable along `rfl` is the identity. -/
@[simp]
theorem castTheoryVar_rfl {ts : TheorySort} (x : TheoryVar Var ts) :
    castTheoryVar (rfl : SortExpr.theory ts = .theory ts) x = x := by rfl

/-- Casting a term along `rfl` is the identity. -/
@[simp]
theorem castTheoryTerm_rfl {ts : TheorySort} (t : Term Sig Var (.theory ts)) :
    castTheoryTerm (rfl : SortExpr.theory ts = .theory ts) t = t := by rfl

/-- Lifting `castTheoryVar hs x` back into `Σ s', Var s'` recovers `⟨s, x⟩`. -/
theorem sigma_castTheoryVar {s : SortExpr UserSort} {ts : TheorySort}
    (hs : s = .theory ts) (x : Var s) :
    (⟨.theory ts, castTheoryVar hs x⟩ : Σ s', Var s') = ⟨s, x⟩ := by
  cases hs; rfl

/-- If `⟨s, x⟩ = ⟨.theory ts, y⟩`, then `castTheoryVar hs x = y`. -/
theorem castTheoryVar_eq_of_sigma_eq {s : SortExpr UserSort} {ts : TheorySort}
    (hs : s = .theory ts) {x : Var s} {y : TheoryVar Var ts}
    (h : (⟨s, x⟩ : Σ s', Var s') = ⟨.theory ts, y⟩) :
    castTheoryVar hs x = y := by
  cases hs
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- Casting a term preserves its variable set. -/
theorem vars_castTheoryTerm {s : SortExpr UserSort} {ts : TheorySort}
    (hs : s = .theory ts) (t : Term Sig Var s) :
    (castTheoryTerm hs t).vars = t.vars := by
  cases hs; rfl

/-- Casting commutes with substitution on terms. -/
theorem castTheoryTerm_subst {s : SortExpr UserSort} {ts : TheorySort}
    (hs : s = .theory ts) (γ : Subst Sig Var) (t : Term Sig Var s) :
    castTheoryTerm hs (t.subst γ) = (castTheoryTerm hs t).subst γ := by
  cases hs; rfl

/-- Casting commutes with `γ` evaluated at a variable. -/
theorem castTheoryTerm_apply_subst {s : SortExpr UserSort} {ts : TheorySort}
    (hs : s = .theory ts) (γ : Subst Sig Var) (x : Var s) :
    castTheoryTerm hs (γ s x) = γ (.theory ts) (castTheoryVar hs x) := by
  cases hs; rfl

/-- Casting preserves multi-step reductions `ReflTransGen (Step R)`. -/
theorem reflTransGen_step_castTheoryTerm {R : LCTRS Sig Var}
    {s : SortExpr UserSort} {ts : TheorySort} (hs : s = .theory ts)
    {t₁ t₂ : Term Sig Var s} (h : Relation.ReflTransGen (Step R) t₁ t₂) :
    Relation.ReflTransGen (Step R) (castTheoryTerm hs t₁) (castTheoryTerm hs t₂) := by
  cases hs; exact h

/-- Two casts of the same term along equalities with the same target sort are equal. -/
theorem castTheoryTerm_proof_irrel {s : SortExpr UserSort} {ts : TheorySort}
    (hs₁ hs₂ : s = .theory ts) (t : Term Sig Var s) :
    castTheoryTerm hs₁ t = castTheoryTerm hs₂ t := by rfl

end CastHelpers

/-! ### Singleton Self-Loop DP Rules and Constraint Preservation -/

section SingletonDP

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w}

/-- A singleton self-loop candidate rule `f#(x₁, ..., xₙ) → f#(t₁, ..., tₙ) [φ]` where
`x₁, ..., xₙ` are pairwise distinct variables (`main.tex:413-418`). -/
structure SingletonRule (Sig : BVSignature.{u, v, w} UserSort)
    (Var : SortExpr UserSort → Type w) : Type (max u v w) where
  /-- The shared marked root symbol `f`. -/
  sym : Sig.TermSym
  /-- The pairwise distinct left-hand side variables `x₁, ..., xₙ`. -/
  lhsVars : (j : Fin (Sig.arity sym)) → Var (Sig.argSort sym j)
  /-- Pairwise distinctness of the left-hand side variables `(x₁, ..., xₙ)`. -/
  lhsVars_injective :
    Function.Injective (fun j : Fin (Sig.arity sym) =>
      (⟨Sig.argSort sym j, lhsVars j⟩ : Σ s, Var s))
  /-- The right-hand side argument terms `t₁, ..., tₙ`. -/
  rhsArgs : (j : Fin (Sig.arity sym)) → Term Sig Var (Sig.argSort sym j)
  /-- The logical constraint `φ : bool`. -/
  constraint : TheoryTerm Sig.ext (TheoryVar Var) .bool

namespace SingletonRule

variable (sr : SingletonRule Sig Var)

/-- The dependency pair `f#(x₁, ..., xₙ) → f#(t₁, ..., tₙ) [φ]` represented by `sr`. -/
def toDP : DP Sig Var :=
  { lhs := ⟨sr.sym, fun j => .var (sr.lhsVars j)⟩
    rhs := ⟨sr.sym, sr.rhsArgs⟩
    constraint := sr.constraint }

/-- The singleton DP problem `{sr.toDP}`. -/
def toDPProblem : Set (DP Sig Var) := {sr.toDP}

/-- Standing self-loop assumption: `sr.toDP` forms a dependency chain of length at least 2
(`main.tex:213, 416`). -/
def FormsSelfLoop (R : LCTRS Sig Var) : Prop :=
  ChainStep R sr.toDP sr.toDP

/-- Standing satisfiability assumption: the constraint `φ` is satisfiable (`main.tex:418`). -/
def ConstraintSatisfiable : Prop :=
  ∃ σ : Valuation (TheoryVar Var), sr.constraint.eval σ = true

/-- Combined standing assumptions for a singleton self-loop DP problem (`main.tex:418`). -/
def IsSingletonSelfLoop (R : LCTRS Sig Var) : Prop :=
  sr.FormsSelfLoop R ∧ sr.ConstraintSatisfiable

/-- Variables of `φ` lifted into the full sorted variable type `Σ s, Var s`. -/
def constraintLiftedVars : Set (Σ s, Var s) :=
  (fun p : Σ ts, TheoryVar Var ts => (⟨.theory p.1, p.2⟩ : Σ s, Var s)) '' sr.constraint.vars

/-- Left-hand side argument variables `{x₁, ..., xₙ}` as a set in `Σ s, Var s`. -/
def lhsVarSet : Set (Σ s, Var s) :=
  Set.range fun j : Fin (Sig.arity sr.sym) => (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s)

/-- Extra logical variables `{y₁, ..., yₘ} = Var(φ) \ {x₁, ..., xₙ}` (`main.tex:430`). -/
def extraConstraintVars : Set (Σ ts, TheoryVar Var ts) :=
  { p ∈ sr.constraint.vars |
      ∀ j : Fin (Sig.arity sr.sym),
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ≠ ⟨.theory p.1, p.2⟩ }

/-- Left-hand side constraint variables `Var(φ) ∩ {x₁, ..., xₙ}` (in theory-variable coordinates).
-/
def lhsConstraintVars : Set (Σ ts, TheoryVar Var ts) :=
  { p ∈ sr.constraint.vars |
      ∃ j : Fin (Sig.arity sr.sym),
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) = ⟨.theory p.1, p.2⟩ }

/-- Semantic evaluation of `∃ y₁, ..., yₘ. φ` at valuation `σ`, where `{y₁, ..., yₘ} =
Var(φ) \ {x₁, ..., xₙ}`. -/
def existsExtra (σ : Valuation (TheoryVar Var)) : Prop :=
  ∃ σ' : Valuation (TheoryVar Var),
    (∀ p, p ∉ sr.extraConstraintVars → σ' p.1 p.2 = σ p.1 p.2) ∧
    sr.constraint.eval σ' = true

/-- Condition `(2)` of constraint preservation (`main.tex:427`): for each `j`, if `x_j ∈ Var(φ)`
then `t_j ∈ T(Σ_theory, V)`. -/
def RhsTheoryOnConstraint : Prop :=
  ∀ (j : Fin (Sig.arity sr.sym)),
    (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars →
    ∃ (ts : TheorySort) (hs : Sig.argSort sr.sym j = .theory ts)
      (tt : TheoryTerm Sig.ext (TheoryVar Var) ts),
      castTheoryTerm hs (sr.rhsArgs j) = Term.ofTheory tt

/-- Given `RhsTheoryOnConstraint`, apply the substitution `θ_S = {x_j ↦ t_j | j ∈ S, x_j ∈ Var(φ)}`
semantically to a valuation `σ`. Every variable `x_j` with `j ∈ S` and `x_j ∈ Var(φ)` receives
`⟦t_j⟧_σ`; all other variables retain `σ`. -/
noncomputable def applyRhsVal (hTh : sr.RhsTheoryOnConstraint)
    (S : Set (Fin (Sig.arity sr.sym))) (σ : Valuation (TheoryVar Var)) :
    Valuation (TheoryVar Var) := by
  classical
  exact fun ts x =>
    if hex : ∃ j : Fin (Sig.arity sr.sym),
        j ∈ S ∧
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) = ⟨.theory ts, x⟩ ∧
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars then
      let j := Classical.choose hex
      have hspec := Classical.choose_spec hex
      have htt := hTh j hspec.2.2
      let ts' := Classical.choose htt
      have hspec2 := Classical.choose_spec htt
      let hs : Sig.argSort sr.sym j = .theory ts' := Classical.choose hspec2
      let tt : TheoryTerm Sig.ext (TheoryVar Var) ts' :=
        Classical.choose (Classical.choose_spec hspec2)
      have hts : ts' = ts := by
        have h1 : Sig.argSort sr.sym j = .theory ts := congrArg Sigma.fst hspec.2.1
        exact SortExpr.theory.inj (hs.symm.trans h1)
      hts ▸ tt.eval σ
    else
      σ ts x

/-- Exact value of `applyRhsVal` on a left-hand side variable `x_j` with `j ∈ S` and
`x_j ∈ Var(φ)`. -/
theorem applyRhsVal_at_lhs {hTh : sr.RhsTheoryOnConstraint}
    {S : Set (Fin (Sig.arity sr.sym))} (σ : Valuation (TheoryVar Var))
    {j : Fin (Sig.arity sr.sym)} (hjS : j ∈ S)
    {ts : TheorySort} (hs : Sig.argSort sr.sym j = .theory ts)
    (hmem : (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars)
    {tt : TheoryTerm Sig.ext (TheoryVar Var) ts}
    (htt : castTheoryTerm hs (sr.rhsArgs j) = Term.ofTheory tt) :
    sr.applyRhsVal hTh S σ ts (castTheoryVar hs (sr.lhsVars j)) = tt.eval σ := by
  have heq_p : (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) =
      ⟨.theory ts, castTheoryVar hs (sr.lhsVars j)⟩ :=
    (sigma_castTheoryVar hs (sr.lhsVars j)).symm
  have hex : ∃ j' : Fin (Sig.arity sr.sym),
      j' ∈ S ∧
      (⟨Sig.argSort sr.sym j', sr.lhsVars j'⟩ : Σ s, Var s) =
        ⟨.theory ts, castTheoryVar hs (sr.lhsVars j)⟩ ∧
      (⟨Sig.argSort sr.sym j', sr.lhsVars j'⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars :=
    ⟨j, hjS, heq_p, hmem⟩
  unfold applyRhsVal
  simp only [hex, ↓reduceDIte]
  have hj_eq : Classical.choose hex = j :=
    sr.lhsVars_injective ((Classical.choose_spec hex).2.1.trans heq_p.symm)
  generalize_proofs hp1 hp2 hp3 hp4
  revert hp1 hp2 hp3 hp4
  rw [hj_eq]
  intro hp1 hp2 hp3 hp4
  have heq_eval : ∀ (ts' : TheorySort) (e : ts' = ts) (hs' : Sig.argSort sr.sym j = .theory ts')
      (tt' : TheoryTerm Sig.ext (TheoryVar Var) ts'),
      castTheoryTerm hs' (sr.rhsArgs j) = Term.ofTheory tt' →
      e ▸ tt'.eval σ = tt.eval σ := by
    rintro _ rfl hs' tt' htt'
    have htt_eq : Term.ofTheory (Sig := Sig) tt' = Term.ofTheory tt := by
      rw [← htt', ← htt, castTheoryTerm_proof_irrel hs' hs]
    rw [Term.ofTheory_inj htt_eq]
  exact heq_eval (Classical.choose hp1) hp4 hp2 (Classical.choose hp3) (Classical.choose_spec hp3)

/-- `applyRhsVal` leaves every variable not matching `x_j` (`j ∈ S`) unchanged. -/
theorem applyRhsVal_of_not_mem {hTh : sr.RhsTheoryOnConstraint}
    {S : Set (Fin (Sig.arity sr.sym))} (σ : Valuation (TheoryVar Var))
    {ts : TheorySort} (x : TheoryVar Var ts)
    (hnot : ∀ j ∈ S,
      (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ≠ ⟨.theory ts, x⟩) :
    sr.applyRhsVal hTh S σ ts x = σ ts x := by
  have hneg : ¬ ∃ j : Fin (Sig.arity sr.sym),
      j ∈ S ∧
      (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) = ⟨.theory ts, x⟩ ∧
      (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars := by
    rintro ⟨j, hjS, heq, _⟩
    exact hnot j hjS heq
  unfold applyRhsVal
  simp only [hneg, ↓reduceDIte]

/-- **Literal Constraint Preservation** (`main.tex:422-431`): rule `sr` preserves its constraint
w.r.t. `Ibar ⊆ Fin (arity f)` iff:
1. `{x_k | k ∉ Ibar} ⊆ Var(φ)`,
2. for each `j`, if `x_j ∈ Var(φ)` then `t_j ∈ T(Σ_theory, V)`, and
3. `(∃ y₁,...,yₘ. φ) ⇔ (∃ y₁,...,yₘ. φ)θ_{Ibar}` is valid. -/
def PreservesConstraint (Ibar : Set (Fin (Sig.arity sr.sym))) : Prop :=
  (∀ k : Fin (Sig.arity sr.sym), k ∉ Ibar →
    (⟨Sig.argSort sr.sym k, sr.lhsVars k⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars) ∧
  ∃ hTh : sr.RhsTheoryOnConstraint,
    ∀ σ : Valuation (TheoryVar Var),
      sr.existsExtra σ ↔ sr.existsExtra (sr.applyRhsVal hTh Ibar σ)

/-- **Scoping repair for Bug B**: for every `j` with `x_j ∈ Var(φ)`, every variable of `t_j` that
belongs to `{x₁, ..., xₙ}` also belongs to `Var(φ)` (so `t_j γ` is a ground theory term under
every respecting substitution `γ`). -/
def RhsConstraintVarsClosed : Prop :=
  ∀ j : Fin (Sig.arity sr.sym),
    (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars →
    (sr.rhsArgs j).vars ∩ sr.lhsVarSet ⊆ sr.constraintLiftedVars

/-- **Literal hypotheses of Theorem 3** (`\label{teiri2}`, `main.tex:497-562`), with `a < l` so
`c : BitVec (l - a - 1)` is well-typed. Refuted as stated in `Counterexamples.lean`. -/
def LiteralTeiri2Hyp (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l)) : Prop :=
  sr.PreservesConstraint {j | j ≠ i} ∧
  ∃ (a : ℕ) (_ : a < l) (c : BitVec (l - a - 1))
    (ti : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
    castTheoryTerm hsort (sr.rhsArgs i) = Term.ofTheory ti ∧
    (∀ σ : Valuation (TheoryVar Var),
      ti.eval σ - σ (.bv l) (castTheoryVar hsort (sr.lhsVars i)) = bvStepConst l a c) ∧
    ∃ (hTh : sr.RhsTheoryOnConstraint)
      (u v : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
      u.vars ⊆ sr.constraint.vars ∧
      v.vars ⊆ sr.constraint.vars ∧
      (∀ σ : Valuation (TheoryVar Var),
        sr.constraint.eval σ = true →
          u.eval σ = u.eval (sr.applyRhsVal hTh Set.univ σ) ∧
          v.eval σ = v.eval (sr.applyRhsVal hTh Set.univ σ) ∧
          BitVec.ule (bvPow2 l a) (v.eval σ - u.eval σ) = true) ∧
      (∀ σ : Valuation (TheoryVar Var),
        (∀ b : BitVec l,
          let σ' := σ.update (castTheoryVar hsort (sr.lhsVars i)) b
          sr.constraint.eval σ' = true →
            (BitVec.ult b (u.eval σ') = true ∨ BitVec.ule (v.eval σ') b = true) ∧
            BitVec.ult (u.eval σ') (v.eval σ') = true) ∨
        (∀ b : BitVec l,
          let σ' := σ.update (castTheoryVar hsort (sr.lhsVars i)) b
          sr.constraint.eval σ' = true →
            BitVec.ule (v.eval σ') b = true ∧ BitVec.ult b (u.eval σ') = true))

/-- **Sharply repaired hypotheses of Theorem 3**: adds `RhsConstraintVarsClosed`
(Bug B repair) and restricts `u, v` to left-hand side constraint variables
`u.vars, v.vars ⊆ Var(φ) ∩ {x₁, ..., xₙ}` (Bug A repair). -/
def RepairedTeiri2Hyp (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l)) : Prop :=
  sr.PreservesConstraint {j | j ≠ i} ∧
  sr.RhsConstraintVarsClosed ∧
  ∃ (a : ℕ) (_ : a < l) (c : BitVec (l - a - 1))
    (ti : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
    castTheoryTerm hsort (sr.rhsArgs i) = Term.ofTheory ti ∧
    (∀ σ : Valuation (TheoryVar Var),
      ti.eval σ - σ (.bv l) (castTheoryVar hsort (sr.lhsVars i)) = bvStepConst l a c) ∧
    ∃ (hTh : sr.RhsTheoryOnConstraint)
      (u v : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
      u.vars ⊆ sr.lhsConstraintVars ∧
      v.vars ⊆ sr.lhsConstraintVars ∧
      (∀ σ : Valuation (TheoryVar Var),
        sr.constraint.eval σ = true →
          u.eval σ = u.eval (sr.applyRhsVal hTh Set.univ σ) ∧
          v.eval σ = v.eval (sr.applyRhsVal hTh Set.univ σ) ∧
          BitVec.ule (bvPow2 l a) (v.eval σ - u.eval σ) = true) ∧
      (∀ σ : Valuation (TheoryVar Var),
        (∀ b : BitVec l,
          let σ' := σ.update (castTheoryVar hsort (sr.lhsVars i)) b
          sr.constraint.eval σ' = true →
            (BitVec.ult b (u.eval σ') = true ∨ BitVec.ule (v.eval σ') b = true) ∧
            BitVec.ult (u.eval σ') (v.eval σ') = true) ∨
        (∀ b : BitVec l,
          let σ' := σ.update (castTheoryVar hsort (sr.lhsVars i)) b
          sr.constraint.eval σ' = true →
            BitVec.ule (v.eval σ') b = true ∧ BitVec.ult b (u.eval σ') = true))

/-- **Literal hypotheses of Theorem 4** (`\label{teiri3}`, `main.tex:685-701`), with `1 ≤ l`.
Refuted as stated in `Counterexamples.lean`. -/
def LiteralTeiri3Hyp (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l)) : Prop :=
  1 ≤ l ∧
  sr.PreservesConstraint {j | j ≠ i} ∧
  ∃ (c : BitVec (l - 1)) (ti : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
    castTheoryTerm hsort (sr.rhsArgs i) = Term.ofTheory ti ∧
    (∀ σ : Valuation (TheoryVar Var),
      ti.eval σ - σ (.bv l) (castTheoryVar hsort (sr.lhsVars i)) = bvStepConst l 0 c) ∧
    (¬ ∃ σ : Valuation (TheoryVar Var),
      ∀ b : BitVec l, sr.constraint.eval (σ.update (castTheoryVar hsort (sr.lhsVars i)) b) = true)

/-- **Sharply repaired hypotheses of Theorem 4**: adds `RhsConstraintVarsClosed`
(Bug B repair), non-dependence of other constraint arguments `t_j` (`j ≠ i`) on the loop variable
`x_i` (Bug C repair), and unsatisfiability of `∀ x_i. ∃ y₁,...,yₘ. φ` (Bug A repair, which reduces
to literal `∀ x_i. φ` unsatisfiable whenever `Var(φ) ⊆ {x₁, ..., xₙ}`). -/
def RepairedTeiri3Hyp (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l)) : Prop :=
  1 ≤ l ∧
  sr.PreservesConstraint {j | j ≠ i} ∧
  sr.RhsConstraintVarsClosed ∧
  (∀ j : Fin (Sig.arity sr.sym), j ≠ i →
    (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars →
    (⟨Sig.argSort sr.sym i, sr.lhsVars i⟩ : Σ s, Var s) ∉ (sr.rhsArgs j).vars) ∧
  ∃ (c : BitVec (l - 1)) (ti : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
    castTheoryTerm hsort (sr.rhsArgs i) = Term.ofTheory ti ∧
    (∀ σ : Valuation (TheoryVar Var),
      ti.eval σ - σ (.bv l) (castTheoryVar hsort (sr.lhsVars i)) = bvStepConst l 0 c) ∧
    (¬ ∃ σ : Valuation (TheoryVar Var),
      ∀ b : BitVec l, sr.existsExtra (σ.update (castTheoryVar hsort (sr.lhsVars i)) b))

/-! ### Semantic API Characterization Lemmas -/

/-- Equation lemma for `sr.toDP`. -/
theorem toDP_eq :
    sr.toDP =
      { lhs := ⟨sr.sym, fun j => .var (sr.lhsVars j)⟩
        rhs := ⟨sr.sym, sr.rhsArgs⟩
        constraint := sr.constraint } := by rfl

/-- Equation lemma for `sr.toDPProblem`. -/
theorem toDPProblem_eq : sr.toDPProblem = {sr.toDP} := by rfl

/-- Characterization of `FormsSelfLoop`. -/
theorem formsSelfLoop_iff (R : LCTRS Sig Var) :
    sr.FormsSelfLoop R ↔ ChainStep R sr.toDP sr.toDP := by rfl

/-- Characterization of `ConstraintSatisfiable`. -/
theorem constraintSatisfiable_iff :
    sr.ConstraintSatisfiable ↔ ∃ σ : Valuation (TheoryVar Var), sr.constraint.eval σ = true := by
  rfl

/-- Characterization of `IsSingletonSelfLoop`. -/
theorem isSingletonSelfLoop_iff (R : LCTRS Sig Var) :
    sr.IsSingletonSelfLoop R ↔ sr.FormsSelfLoop R ∧ sr.ConstraintSatisfiable := by rfl

/-- Characterization of membership in `sr.constraintLiftedVars`. -/
theorem mem_constraintLiftedVars_iff (p : Σ s, Var s) :
    p ∈ sr.constraintLiftedVars ↔
      ∃ q ∈ sr.constraint.vars, (⟨.theory q.1, q.2⟩ : Σ s, Var s) = p := by rfl

/-- Characterization of membership in `sr.lhsVarSet`. -/
theorem mem_lhsVarSet_iff (p : Σ s, Var s) :
    p ∈ sr.lhsVarSet ↔
      ∃ j : Fin (Sig.arity sr.sym), (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) = p := by
  rfl

/-- Characterization of membership in `sr.extraConstraintVars`. -/
theorem mem_extraConstraintVars_iff (p : Σ ts, TheoryVar Var ts) :
    p ∈ sr.extraConstraintVars ↔
      p ∈ sr.constraint.vars ∧
      ∀ j : Fin (Sig.arity sr.sym),
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ≠ ⟨.theory p.1, p.2⟩ := by rfl

/-- Characterization of membership in `sr.lhsConstraintVars`. -/
theorem mem_lhsConstraintVars_iff (p : Σ ts, TheoryVar Var ts) :
    p ∈ sr.lhsConstraintVars ↔
      p ∈ sr.constraint.vars ∧
      ∃ j : Fin (Sig.arity sr.sym),
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) = ⟨.theory p.1, p.2⟩ := by rfl

/-- Characterization of `sr.existsExtra`. -/
theorem existsExtra_iff (σ : Valuation (TheoryVar Var)) :
    sr.existsExtra σ ↔
      ∃ σ' : Valuation (TheoryVar Var),
        (∀ p, p ∉ sr.extraConstraintVars → σ' p.1 p.2 = σ p.1 p.2) ∧
        sr.constraint.eval σ' = true := by rfl

/-- Characterization of `sr.RhsTheoryOnConstraint`. -/
theorem rhsTheoryOnConstraint_iff :
    sr.RhsTheoryOnConstraint ↔
      ∀ (j : Fin (Sig.arity sr.sym)),
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars →
        ∃ (ts : TheorySort) (hs : Sig.argSort sr.sym j = .theory ts)
          (tt : TheoryTerm Sig.ext (TheoryVar Var) ts),
          castTheoryTerm hs (sr.rhsArgs j) = Term.ofTheory tt := by rfl

/-- Characterization of `sr.PreservesConstraint`. -/
theorem preservesConstraint_iff (Ibar : Set (Fin (Sig.arity sr.sym))) :
    sr.PreservesConstraint Ibar ↔
      (∀ k : Fin (Sig.arity sr.sym), k ∉ Ibar →
        (⟨Sig.argSort sr.sym k, sr.lhsVars k⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars) ∧
      ∃ hTh : sr.RhsTheoryOnConstraint,
        ∀ σ : Valuation (TheoryVar Var),
          sr.existsExtra σ ↔ sr.existsExtra (sr.applyRhsVal hTh Ibar σ) := by rfl

/-- Characterization of `sr.RhsConstraintVarsClosed`. -/
theorem rhsConstraintVarsClosed_iff :
    sr.RhsConstraintVarsClosed ↔
      ∀ j : Fin (Sig.arity sr.sym),
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars →
        (sr.rhsArgs j).vars ∩ sr.lhsVarSet ⊆ sr.constraintLiftedVars := by rfl

/-- Characterization of `sr.LiteralTeiri2Hyp`. -/
theorem literalTeiri2Hyp_iff (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l)) :
    sr.LiteralTeiri2Hyp i l hsort ↔
      sr.PreservesConstraint {j | j ≠ i} ∧
      ∃ (a : ℕ) (_ : a < l) (c : BitVec (l - a - 1))
        (ti : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
        castTheoryTerm hsort (sr.rhsArgs i) = Term.ofTheory ti ∧
        (∀ σ : Valuation (TheoryVar Var),
          ti.eval σ - σ (.bv l) (castTheoryVar hsort (sr.lhsVars i)) = bvStepConst l a c) ∧
        ∃ (hTh : sr.RhsTheoryOnConstraint)
          (u v : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
          u.vars ⊆ sr.constraint.vars ∧
          v.vars ⊆ sr.constraint.vars ∧
          (∀ σ : Valuation (TheoryVar Var),
            sr.constraint.eval σ = true →
              u.eval σ = u.eval (sr.applyRhsVal hTh Set.univ σ) ∧
              v.eval σ = v.eval (sr.applyRhsVal hTh Set.univ σ) ∧
              BitVec.ule (bvPow2 l a) (v.eval σ - u.eval σ) = true) ∧
          (∀ σ : Valuation (TheoryVar Var),
            (∀ b : BitVec l,
              let σ' := σ.update (castTheoryVar hsort (sr.lhsVars i)) b
              sr.constraint.eval σ' = true →
                (BitVec.ult b (u.eval σ') = true ∨ BitVec.ule (v.eval σ') b = true) ∧
                BitVec.ult (u.eval σ') (v.eval σ') = true) ∨
            (∀ b : BitVec l,
              let σ' := σ.update (castTheoryVar hsort (sr.lhsVars i)) b
              sr.constraint.eval σ' = true →
                BitVec.ule (v.eval σ') b = true ∧ BitVec.ult b (u.eval σ') = true)) := by rfl

/-- Characterization of `sr.RepairedTeiri2Hyp`. -/
theorem repairedTeiri2Hyp_iff (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l)) :
    sr.RepairedTeiri2Hyp i l hsort ↔
      sr.PreservesConstraint {j | j ≠ i} ∧
      sr.RhsConstraintVarsClosed ∧
      ∃ (a : ℕ) (_ : a < l) (c : BitVec (l - a - 1))
        (ti : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
        castTheoryTerm hsort (sr.rhsArgs i) = Term.ofTheory ti ∧
        (∀ σ : Valuation (TheoryVar Var),
          ti.eval σ - σ (.bv l) (castTheoryVar hsort (sr.lhsVars i)) = bvStepConst l a c) ∧
        ∃ (hTh : sr.RhsTheoryOnConstraint)
          (u v : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
          u.vars ⊆ sr.lhsConstraintVars ∧
          v.vars ⊆ sr.lhsConstraintVars ∧
          (∀ σ : Valuation (TheoryVar Var),
            sr.constraint.eval σ = true →
              u.eval σ = u.eval (sr.applyRhsVal hTh Set.univ σ) ∧
              v.eval σ = v.eval (sr.applyRhsVal hTh Set.univ σ) ∧
              BitVec.ule (bvPow2 l a) (v.eval σ - u.eval σ) = true) ∧
          (∀ σ : Valuation (TheoryVar Var),
            (∀ b : BitVec l,
              let σ' := σ.update (castTheoryVar hsort (sr.lhsVars i)) b
              sr.constraint.eval σ' = true →
                (BitVec.ult b (u.eval σ') = true ∨ BitVec.ule (v.eval σ') b = true) ∧
                BitVec.ult (u.eval σ') (v.eval σ') = true) ∨
            (∀ b : BitVec l,
              let σ' := σ.update (castTheoryVar hsort (sr.lhsVars i)) b
              sr.constraint.eval σ' = true →
                BitVec.ule (v.eval σ') b = true ∧ BitVec.ult b (u.eval σ') = true)) := by rfl

/-- Characterization of `sr.LiteralTeiri3Hyp`. -/
theorem literalTeiri3Hyp_iff (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l)) :
    sr.LiteralTeiri3Hyp i l hsort ↔
      1 ≤ l ∧
      sr.PreservesConstraint {j | j ≠ i} ∧
      ∃ (c : BitVec (l - 1)) (ti : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
        castTheoryTerm hsort (sr.rhsArgs i) = Term.ofTheory ti ∧
        (∀ σ : Valuation (TheoryVar Var),
          ti.eval σ - σ (.bv l) (castTheoryVar hsort (sr.lhsVars i)) = bvStepConst l 0 c) ∧
        (¬ ∃ σ : Valuation (TheoryVar Var),
          ∀ b : BitVec l,
            sr.constraint.eval (σ.update (castTheoryVar hsort (sr.lhsVars i)) b) = true) := by rfl

/-- Characterization of `sr.RepairedTeiri3Hyp`. -/
theorem repairedTeiri3Hyp_iff (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l)) :
    sr.RepairedTeiri3Hyp i l hsort ↔
      1 ≤ l ∧
      sr.PreservesConstraint {j | j ≠ i} ∧
      sr.RhsConstraintVarsClosed ∧
      (∀ j : Fin (Sig.arity sr.sym), j ≠ i →
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars →
        (⟨Sig.argSort sr.sym i, sr.lhsVars i⟩ : Σ s, Var s) ∉ (sr.rhsArgs j).vars) ∧
      ∃ (c : BitVec (l - 1)) (ti : TheoryTerm Sig.ext (TheoryVar Var) (.bv l)),
        castTheoryTerm hsort (sr.rhsArgs i) = Term.ofTheory ti ∧
        (∀ σ : Valuation (TheoryVar Var),
          ti.eval σ - σ (.bv l) (castTheoryVar hsort (sr.lhsVars i)) = bvStepConst l 0 c) ∧
        (¬ ∃ σ : Valuation (TheoryVar Var),
          ∀ b : BitVec l, sr.existsExtra (σ.update (castTheoryVar hsort (sr.lhsVars i)) b)) := by
  rfl

/-! ### Valuation Extraction Along an Infinite Singleton Chain -/

/-- Along any infinite chain of `sr.toDP`, if `RhsConstraintVarsClosed` holds, then each
respecting substitution `γ k` yields a total valuation `σ k` such that `φ.eval (σ k) = true`
and `σ (k + 1)` at `x_j` equals `tt_j.eval (σ k)` for every `j` with `x_j ∈ Var(φ)` and theory
RHS `tt_j`. -/
private theorem chain_step_valuations {R : LCTRS Sig Var}
    (hClosed : sr.RhsConstraintVarsClosed)
    {γ : ℕ → Subst Sig Var}
    (hresp : ∀ k, sr.toDP.Respects (γ k))
    (hsteps : ∀ k, Relation.ReflTransGen (MarkedStep R)
      (sr.toDP.rhs.subst (γ k)) (sr.toDP.lhs.subst (γ (k + 1)))) :
    ∃ σ : ℕ → Valuation (TheoryVar Var),
      (∀ k, sr.constraint.eval (σ k) = true) ∧
      (∀ k (j : Fin (Sig.arity sr.sym)) (ts : TheorySort)
        (hs : Sig.argSort sr.sym j = .theory ts)
        (tt : TheoryTerm Sig.ext (TheoryVar Var) ts),
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars →
        castTheoryTerm hs (sr.rhsArgs j) = Term.ofTheory tt →
        σ (k + 1) ts (castTheoryVar hs (sr.lhsVars j)) = tt.eval (σ k)) := by
  have hval_k : ∀ k : ℕ, ∃ σk : Valuation (TheoryVar Var),
      sr.constraint.eval σk = true ∧
      (∀ ts (x : TheoryVar Var ts),
        (⟨ts, x⟩ ∈ sr.constraint.vars ∨
          ((⟨.theory ts, x⟩ : Σ s, Var s) ∈ sr.toDP.rhs.vars ∧
           (⟨.theory ts, x⟩ : Σ s, Var s) ∉ sr.toDP.lhs.vars)) →
        γ k (.theory ts) x = .val ts (σk ts x)) := by
    intro k
    have hrk := (DP.respects_iff sr.toDP (γ k)).mp (hresp k)
    obtain ⟨σ₀, hσ₀, hev₀⟩ := (Subst.satisfies_iff).mp hrk.1
    classical
    let σk : Valuation (TheoryVar Var) := fun ts x =>
      if h : (γ k (.theory ts) x).IsValue then
        Classical.choose (Term.isValue_theory_iff.mp h)
      else
        σ₀ ts x
    have hσk_val : ∀ ts (x : TheoryVar Var ts), (γ k (.theory ts) x).IsValue →
        γ k (.theory ts) x = .val ts (σk ts x) := by
      intro ts x hv
      simp only [σk, hv, ↓reduceDIte]
      exact Classical.choose_spec (Term.isValue_theory_iff.mp hv)
    have hσk_con : ∀ p ∈ sr.constraint.vars, σk p.1 p.2 = σ₀ p.1 p.2 := by
      rintro ⟨ts, x⟩ hp
      have h1 : γ k (.theory ts) x = .val ts (σ₀ ts x) := hσ₀ ts x hp
      have hv : (γ k (.theory ts) x).IsValue := by rw [h1]; exact .mk ts (σ₀ ts x)
      have h2 : γ k (.theory ts) x = .val ts (σk ts x) := hσk_val ts x hv
      exact Term.val_inj (h2.symm.trans h1)
    refine ⟨σk, ?_, ?_⟩
    · rw [TheoryTerm.eval_congr sr.constraint hσk_con]; exact hev₀
    · intro ts x hx
      apply hσk_val
      rcases hx with hcon | ⟨hrhs, hnlhs⟩
      · rw [hσ₀ ts x hcon]; exact .mk ts (σ₀ ts x)
      · exact hrk.2 ⟨.theory ts, x⟩ hrhs hnlhs
  let σ : ℕ → Valuation (TheoryVar Var) := fun k => Classical.choose (hval_k k)
  have hσ_spec : ∀ k, sr.constraint.eval (σ k) = true ∧
      (∀ ts (x : TheoryVar Var ts),
        (⟨ts, x⟩ ∈ sr.constraint.vars ∨
          ((⟨.theory ts, x⟩ : Σ s, Var s) ∈ sr.toDP.rhs.vars ∧
           (⟨.theory ts, x⟩ : Σ s, Var s) ∉ sr.toDP.lhs.vars)) →
        γ k (.theory ts) x = .val ts (σ k ts x)) :=
    fun k => Classical.choose_spec (hval_k k)
  refine ⟨σ, fun k => (hσ_spec k).1, ?_⟩
  intro k j ts hs tt hj_mem htt
  have hcomp := (reflTransGen_markedStep_iff sr.sym
    (fun m => (sr.rhsArgs m).subst (γ k))
    (fun m => (Term.var (sr.lhsVars m)).subst (γ (k + 1)))).mp (hsteps k) j
  rw [Term.subst_var] at hcomp
  have hcomp' : Relation.ReflTransGen (Step R)
      ((Term.ofTheory tt).subst (γ k))
      (γ (k + 1) (.theory ts) (castTheoryVar hs (sr.lhsVars j))) := by
    have h1 := reflTransGen_step_castTheoryTerm hs hcomp
    rwa [castTheoryTerm_subst, htt, castTheoryTerm_apply_subst] at h1
  have htt_vals : ∀ ts' (x : TheoryVar Var ts'), ⟨ts', x⟩ ∈ tt.vars →
      γ k (.theory ts') x = .val ts' (σ k ts' x) := by
    intro ts' x hx
    apply (hσ_spec k).2 ts' x
    have hx_rhsArg : (⟨.theory ts', x⟩ : Σ s, Var s) ∈ (sr.rhsArgs j).vars := by
      have hvars : (Term.ofTheory (Sig := Sig) tt).vars = (sr.rhsArgs j).vars := by
        rw [← htt, vars_castTheoryTerm]
      rw [← hvars, Term.vars_ofTheory]
      exact ⟨⟨ts', x⟩, hx, rfl⟩
    by_cases hlhs : (⟨.theory ts', x⟩ : Σ s, Var s) ∈ sr.lhsVarSet
    · left
      have hmem_con := hClosed j hj_mem ⟨hx_rhsArg, hlhs⟩
      rcases hmem_con with ⟨⟨ts₂, x₂⟩, h2, heq2⟩
      injection heq2 with hts_eq hx_heq
      have hts_eq' : ts₂ = ts' := SortExpr.theory.inj hts_eq
      subst hts_eq'
      have hx_eq : x₂ = x := eq_of_heq hx_heq
      subst hx_eq
      exact h2
    · right
      refine ⟨?_, ?_⟩
      · simp only [toDP, MarkedTerm.vars_mk]
        exact Set.mem_iUnion.mpr ⟨j, hx_rhsArg⟩
      · simp only [toDP, MarkedTerm.vars_mk, Term.vars_var, Set.mem_iUnion,
          Set.mem_singleton_iff]
        rintro ⟨m, hm⟩
        exact hlhs ⟨m, hm.symm⟩
  have hsubst_closed := Term.ofTheory_subst_of_valuation tt (γ k) (σ k) htt_vals
  rw [hsubst_closed] at hcomp'
  have hxj_in_con : ⟨ts, castTheoryVar hs (sr.lhsVars j)⟩ ∈ sr.constraint.vars := by
    rcases hj_mem with ⟨⟨ts₂, x₂⟩, h2, heq2⟩
    have hts_eq : ts₂ = ts := SortExpr.theory.inj ((congrArg Sigma.fst heq2).trans hs)
    subst hts_eq
    have hx_eq : castTheoryVar hs (sr.lhsVars j) = x₂ :=
      castTheoryVar_eq_of_sigma_eq hs heq2.symm
    rw [hx_eq]
    exact h2
  have hrhs_val : γ (k + 1) (.theory ts) (castTheoryVar hs (sr.lhsVars j)) =
      .val ts (σ (k + 1) ts (castTheoryVar hs (sr.lhsVars j))) :=
    (hσ_spec (k + 1)).2 ts (castTheoryVar hs (sr.lhsVars j)) (Or.inl hxj_in_con)
  rw [hrhs_val] at hcomp'
  have hclosed_tt : (tt.subst fun ts' x => TheoryTerm.val ts' (σ k ts' x)).vars = ∅ := by
    have haux : ∀ {s : TheorySort} (t : TheoryTerm Sig.ext (TheoryVar Var) s),
        (t.subst fun ts' x => TheoryTerm.val ts' (σ k ts' x)).vars = ∅ := by
      intro s t
      induction t with
      | var x => simp
      | app f args ih =>
        ext p
        simp only [TheoryTerm.subst_app, TheoryTerm.vars_app, Set.mem_iUnion,
          Set.mem_empty_iff_false, iff_false, not_exists]
        intro m hm
        rw [ih m] at hm
        exact hm
    exact haux tt
  have hev := eval_eq_of_reflTransGen_val hclosed_tt hcomp' (σ k)
  rw [TheoryTerm.eval_subst] at hev
  simpa only [TheoryTerm.eval_val] using hev.symm

end SingletonRule

end SingletonDP

/-! ### Repaired Theorem 3, Repaired Theorem 4, and `Proc_SSR`
-/

section MainSelfLoopTheorems

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w}

/-- Helper: adding `Δ` at each step yields `b 0 + BitVec.ofNat l k * Δ`. -/
private theorem bitVec_iter_add {l : ℕ} (Δ : BitVec l) (seq : ℕ → BitVec l)
    (hstep : ∀ k, seq (k + 1) = seq k + Δ) (k : ℕ) :
    seq k = seq 0 + BitVec.ofNat l k * Δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep k, ih]
    have hsucc : BitVec.ofNat l (k + 1) = BitVec.ofNat l k + BitVec.ofNat l 1 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
    have hone : BitVec.ofNat l 1 * Δ = Δ := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hsucc, add_mul, hone]
    abel

/-- **Repaired Theorem 3** (`\label{teiri2}`, `main.tex:473-564`): Under the sharply repaired
hypotheses `RepairedTeiri2Hyp` (adding variable-scoping conditions `RhsConstraintVarsClosed` and
`u.vars, v.vars ⊆ Var(φ) ∩ {x₁, ..., xₙ}`), the singleton DP problem `{sr.toDP}` is chain-free. -/
theorem theorem_teiri2_repaired {R : LCTRS Sig Var} (sr : SingletonRule Sig Var)
    (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l))
    (hhyp : sr.RepairedTeiri2Hyp i l hsort) :
    ChainFree R sr.toDPProblem := by
  obtain ⟨⟨hxi_in, _, _⟩, hClosed, a, ha, c, ti, hti, hstep_ti, hTh, u, v, hu_vars, hv_vars,
    h6a, h6b⟩ := hhyp
  have hxi_mem : (⟨Sig.argSort sr.sym i, sr.lhsVars i⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars :=
    hxi_in i (by simp)
  rw [chainFree_iff, hasInfiniteChain_iff]
  rintro ⟨ρ, γ, hmem, hresp, hsteps⟩
  have hρ_eq : ∀ k, ρ k = sr.toDP := fun k => hmem k
  have hresp' : ∀ k, sr.toDP.Respects (γ k) := fun k => by rw [← hρ_eq k]; exact hresp k
  have hsteps' : ∀ k, Relation.ReflTransGen (MarkedStep R)
      (sr.toDP.rhs.subst (γ k)) (sr.toDP.lhs.subst (γ (k + 1))) := fun k => by
    have hk := hsteps k
    rwa [hρ_eq k, hρ_eq (k + 1)] at hk
  obtain ⟨σ, hσ_con, hσ_step⟩ := sr.chain_step_valuations hClosed hresp' hsteps'
  let xi : TheoryVar Var (.bv l) := castTheoryVar hsort (sr.lhsVars i)
  let Δ : BitVec l := bvStepConst l a c
  -- Step 1: Along the chain, `σ k (.bv l) xi` advances by `+ Δ` at every step.
  have hxi_step : ∀ k : ℕ, σ (k + 1) (.bv l) xi = σ k (.bv l) xi + Δ := by
    intro k
    have h1 := hσ_step k i (.bv l) hsort ti hxi_mem hti
    have h2 := hstep_ti (σ k)
    rw [h1]
    have : ti.eval (σ k) = σ k (.bv l) xi + (ti.eval (σ k) - σ k (.bv l) xi) := by abel
    rw [this, h2]
  have hxi_iter : ∀ k : ℕ, σ k (.bv l) xi = σ 0 (.bv l) xi + BitVec.ofNat l k * Δ :=
    bitVec_iter_add Δ (fun k => σ k (.bv l) xi) hxi_step
  -- Step 2: `σ (k + 1)` agrees with `sr.applyRhsVal hTh Set.univ (σ k)` on `sr.lhsConstraintVars`.
  have hagree : ∀ k : ℕ, ∀ p ∈ sr.lhsConstraintVars,
      σ (k + 1) p.1 p.2 = sr.applyRhsVal hTh Set.univ (σ k) p.1 p.2 := by
    rintro k ⟨ts, x⟩ ⟨hcon_p, j, hj_eq⟩
    have hj_sort : Sig.argSort sr.sym j = .theory ts := congrArg Sigma.fst hj_eq
    have hj_var : castTheoryVar hj_sort (sr.lhsVars j) = x :=
      castTheoryVar_eq_of_sigma_eq hj_sort hj_eq
    have hj_mem : (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈
        sr.constraintLiftedVars := by
      rw [hj_eq]
      exact ⟨⟨ts, x⟩, hcon_p, rfl⟩
    obtain ⟨ts', hs', tt, htt⟩ := hTh j hj_mem
    have hts : ts' = ts := SortExpr.theory.inj (hs'.symm.trans hj_sort)
    subst hts
    rw [← hj_var]
    rw [hσ_step k j ts' hs' tt hj_mem htt,
      sr.applyRhsVal_at_lhs (σ k) (Set.mem_univ j) hs' hj_mem htt]
  -- Step 3: `u` and `v` evaluate to constants `U, V` along the entire chain.
  have hu_const : ∀ k : ℕ, u.eval (σ k) = u.eval (σ 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, (h6a (σ k) (hσ_con k)).1]
      exact TheoryTerm.eval_congr u fun p hp => hagree k p (hu_vars hp)
  have hv_const : ∀ k : ℕ, v.eval (σ k) = v.eval (σ 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, (h6a (σ k) (hσ_con k)).2.1]
      exact TheoryTerm.eval_congr v fun p hp => hagree k p (hv_vars hp)
  -- Step 4: Apply the cyclic-interval hitting lemma to `(σ 0 xi, U, V)`.
  set U : BitVec l := u.eval (σ 0)
  set V : BitVec l := v.eval (σ 0)
  have hgap : BitVec.ule (bvPow2 l a) (V - U) = true := (h6a (σ 0) (hσ_con 0)).2.2
  obtain ⟨_, k, hhit_lt, hhit_gt⟩ :=
    bitVec_step_hits_cyclic_interval ha c (σ 0 (.bv l) xi) U V hgap
  -- Step 5: Instantiate `(6b)` at `σ k` and `b := σ k (.bv l) xi`, obtaining a contradiction.
  have h6b_k := h6b (σ k)
  have hupd_k : (σ k).update xi (σ k (.bv l) xi) = σ k := by
    funext ts y
    by_cases h : (⟨ts, y⟩ : Σ t, TheoryVar Var t) = ⟨.bv l, xi⟩
    · rcases h with ⟨⟩
      exact Valuation.update_self (σ k) xi (σ k (.bv l) xi)
    · exact Valuation.update_ne (σ k) h (σ k (.bv l) xi)
  have hb_eq : σ k (.bv l) xi = σ 0 (.bv l) xi + BitVec.ofNat l k * Δ := hxi_iter k
  rcases h6b_k with hcase1 | hcase2
  · have h1 := hcase1 (σ k (.bv l) xi)
    dsimp only at h1
    rw [hupd_k, hu_const k, hv_const k] at h1
    obtain ⟨hdisj, hUV⟩ := h1 (hσ_con k)
    have ⟨hUle, hltV⟩ := hhit_lt hUV
    rw [← hb_eq] at hUle hltV
    rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hUle
    rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hltV
    rcases hdisj with hltU | hVle
    · rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hltU; omega
    · rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hVle; omega
  · have h2 := hcase2 (σ k (.bv l) xi)
    dsimp only at h2
    rw [hupd_k, hu_const k, hv_const k] at h2
    obtain ⟨hVle, hltU⟩ := h2 (hσ_con k)
    have hVU : BitVec.ult V U = true := by
      rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hVle
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hltU ⊢
      omega
    have hhit := hhit_gt hVU
    rw [← hb_eq] at hhit
    rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hVle
    rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hltU
    rcases hhit with hUle | hltV
    · rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hUle; omega
    · rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hltV; omega

/-- **Repaired Theorem 4** (`\label{teiri3}`, `main.tex:664-703`): Under the sharply repaired
hypotheses `RepairedTeiri3Hyp` (adding `RhsConstraintVarsClosed`, non-dependence of `t_j` for
`j ≠ i` on `x_i`, and unsatisfiability of `∀ x_i. ∃ y₁,...,yₘ. φ`), the singleton DP problem
`{sr.toDP}` is chain-free. -/
theorem theorem_teiri3_repaired {R : LCTRS Sig Var} (sr : SingletonRule Sig Var)
    (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l))
    (hhyp : sr.RepairedTeiri3Hyp i l hsort) :
    ChainFree R sr.toDPProblem := by
  obtain ⟨hl, ⟨hxi_in, hTh, hpres⟩, hClosed, hno_xi, c, ti, hti, hstep_ti, hunsat⟩ := hhyp
  have hxi_mem : (⟨Sig.argSort sr.sym i, sr.lhsVars i⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars :=
    hxi_in i (by simp)
  rw [chainFree_iff, hasInfiniteChain_iff]
  rintro ⟨ρ, γ, hmem, hresp, hsteps⟩
  have hρ_eq : ∀ k, ρ k = sr.toDP := fun k => hmem k
  have hresp' : ∀ k, sr.toDP.Respects (γ k) := fun k => by rw [← hρ_eq k]; exact hresp k
  have hsteps' : ∀ k, Relation.ReflTransGen (MarkedStep R)
      (sr.toDP.rhs.subst (γ k)) (sr.toDP.lhs.subst (γ (k + 1))) := fun k => by
    have hk := hsteps k
    rwa [hρ_eq k, hρ_eq (k + 1)] at hk
  obtain ⟨σ, hσ_con, hσ_step⟩ := sr.chain_step_valuations hClosed hresp' hsteps'
  let xi : TheoryVar Var (.bv l) := castTheoryVar hsort (sr.lhsVars i)
  let Δ : BitVec l := bvStepConst l 0 c
  -- Step 1: Along the chain, `σ k (.bv l) xi` advances by the odd step `+ Δ`.
  have hxi_step : ∀ k : ℕ, σ (k + 1) (.bv l) xi = σ k (.bv l) xi + Δ := by
    intro k
    have h1 := hσ_step k i (.bv l) hsort ti hxi_mem hti
    have h2 := hstep_ti (σ k)
    rw [h1]
    have : ti.eval (σ k) = σ k (.bv l) xi + (ti.eval (σ k) - σ k (.bv l) xi) := by abel
    rw [this, h2]
  have hxi_iter : ∀ k : ℕ, σ k (.bv l) xi = σ 0 (.bv l) xi + BitVec.ofNat l k * Δ :=
    bitVec_iter_add Δ (fun k => σ k (.bv l) xi) hxi_step
  -- Step 2: The set `{b | (∃ y⃗. φ)[x_i ↦ b] holds at σ k}` is invariant in `k`.
  have hinv_step : ∀ (k : ℕ) (b : BitVec l),
      sr.existsExtra ((σ k).update xi b) ↔ sr.existsExtra ((σ (k + 1)).update xi b) := by
    intro k b
    rw [hpres ((σ k).update xi b)]
    have hcongr_exists : ∀ (τ₁ τ₂ : Valuation (TheoryVar Var)),
        (∀ p ∈ sr.constraint.vars, p ∉ sr.extraConstraintVars → τ₁ p.1 p.2 = τ₂ p.1 p.2) →
        (sr.existsExtra τ₁ ↔ sr.existsExtra τ₂) := by
      intro τ₁ τ₂ hEq
      have hdir : ∀ (α β : Valuation (TheoryVar Var)),
          (∀ p ∈ sr.constraint.vars, p ∉ sr.extraConstraintVars → α p.1 p.2 = β p.1 p.2) →
          sr.existsExtra α → sr.existsExtra β := by
        intro α β hAB ⟨σ', hσ'_out, hσ'_ev⟩
        classical
        let σ'' : Valuation (TheoryVar Var) := fun ts x =>
          if ⟨ts, x⟩ ∈ sr.extraConstraintVars then σ' ts x else β ts x
        refine ⟨σ'', ?_, ?_⟩
        · rintro ⟨ts, x⟩ hnot
          simp [σ'', hnot]
        · rw [← hσ'_ev]
          apply TheoryTerm.eval_congr
          rintro ⟨ts, x⟩ hmem
          by_cases hex : ⟨ts, x⟩ ∈ sr.extraConstraintVars
          · simp [σ'', hex]
          · simp only [σ'', hex, ↓reduceIte]
            rw [hσ'_out ⟨ts, x⟩ hex, hAB ⟨ts, x⟩ hmem hex]
      exact ⟨hdir τ₁ τ₂ hEq, hdir τ₂ τ₁ fun p hp1 hp2 => (hEq p hp1 hp2).symm⟩
    apply hcongr_exists
    rintro ⟨ts, x⟩ hcon_p hnot_extra
    have hex_j : ∃ j : Fin (Sig.arity sr.sym),
        (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) = ⟨.theory ts, x⟩ := by
      by_contra hno
      push Not at hno
      exact hnot_extra ⟨hcon_p, hno⟩
    obtain ⟨j, hj_eq⟩ := hex_j
    have hj_sort : Sig.argSort sr.sym j = .theory ts := congrArg Sigma.fst hj_eq
    have hj_var : castTheoryVar hj_sort (sr.lhsVars j) = x :=
      castTheoryVar_eq_of_sigma_eq hj_sort hj_eq
    by_cases hji : j = i
    · subst hji
      have hts : ts = .bv l := SortExpr.theory.inj (hj_sort.symm.trans hsort)
      subst hts
      have hx_xi : x = xi := hj_var.symm
      subst hx_xi
      have hnot_in : ∀ m ∈ ({m | m ≠ j} : Set (Fin (Sig.arity sr.sym))),
          (⟨Sig.argSort sr.sym m, sr.lhsVars m⟩ : Σ s, Var s) ≠ ⟨.theory (.bv l), xi⟩ := by
        intro m hm heq
        exact hm (sr.lhsVars_injective (heq.trans (sigma_castTheoryVar hsort (sr.lhsVars j))))
      rw [sr.applyRhsVal_of_not_mem _ xi hnot_in, Valuation.update_self, Valuation.update_self]
    · have hj_mem : (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈
          sr.constraintLiftedVars := by
        rw [hj_eq]
        exact ⟨⟨ts, x⟩, hcon_p, rfl⟩
      obtain ⟨ts', hs', tt, htt⟩ := hTh j hj_mem
      have hts : ts' = ts := SortExpr.theory.inj (hs'.symm.trans hj_sort)
      subst hts
      rw [← hj_var, sr.applyRhsVal_at_lhs ((σ k).update xi b) hji hs' hj_mem htt]
      have hne_xi : (⟨ts', castTheoryVar hs' (sr.lhsVars j)⟩ : Σ t, TheoryVar Var t) ≠
          ⟨.bv l, xi⟩ := by
        intro heq
        have heq_s : (⟨.theory ts', castTheoryVar hs' (sr.lhsVars j)⟩ : Σ s, Var s) =
            ⟨.theory (.bv l), xi⟩ :=
          congrArg (fun p : Σ t, TheoryVar Var t => (⟨.theory p.1, p.2⟩ : Σ s, Var s)) heq
        rw [sigma_castTheoryVar hs' (sr.lhsVars j), sigma_castTheoryVar hsort (sr.lhsVars i)]
          at heq_s
        exact hji (sr.lhsVars_injective heq_s)
      rw [Valuation.update_ne (σ (k + 1)) hne_xi b, hσ_step k j ts' hs' tt hj_mem htt]
      apply TheoryTerm.eval_congr
      intro p hp
      have hp_ne : p ≠ ⟨.bv l, xi⟩ := by
        intro hp_eq
        subst hp_eq
        have hxi_in_rhs : (⟨Sig.argSort sr.sym i, sr.lhsVars i⟩ : Σ s, Var s) ∈
            (sr.rhsArgs j).vars := by
          have hvars : (Term.ofTheory (Sig := Sig) tt).vars = (sr.rhsArgs j).vars := by
            rw [← htt, vars_castTheoryTerm]
          rw [← hvars, Term.vars_ofTheory]
          exact ⟨⟨.bv l, xi⟩, hp, sigma_castTheoryVar hsort (sr.lhsVars i)⟩
        exact hno_xi j hji hj_mem hxi_in_rhs
      exact Valuation.update_ne (σ k) hp_ne b
  have hinv : ∀ (k : ℕ) (b : BitVec l),
      sr.existsExtra ((σ k).update xi b) ↔ sr.existsExtra ((σ 0).update xi b) := by
    intro k b
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact (hinv_step k b).symm.trans ih
  -- Step 3: By unsatisfiability of `∀ x_i. ∃ y⃗. φ`, pick `u₀ : BitVec l` falsifying it at `σ 0`.
  have hex_forb : ∃ u₀ : BitVec l, ¬ sr.existsExtra ((σ 0).update xi u₀) := by
    by_contra hall
    push Not at hall
    exact hunsat ⟨σ 0, hall⟩
  obtain ⟨u₀, hu₀⟩ := hex_forb
  -- Step 4: Since `Δ` is odd, some `k` hits `σ k (.bv l) xi = u₀`, contradicting `φ.eval (σ k)`.
  obtain ⟨k, hk⟩ := bitVec_odd_step_surjective hl c (σ 0 (.bv l) xi) u₀
  have hhit : σ k (.bv l) xi = u₀ := (hxi_iter k).trans hk
  have hsat_k : sr.existsExtra ((σ k).update xi u₀) := by
    refine ⟨σ k, ?_, hσ_con k⟩
    intro p _
    rw [← hhit]
    by_cases h : p = ⟨.bv l, xi⟩
    · subst h; rw [Valuation.update_self]
    · rw [Valuation.update_ne (σ k) h]
  exact hu₀ ((hinv k u₀).mp hsat_k)

/-- Corollary of `theorem_teiri3_repaired`: when `φ` has no extra logical variables outside
`{x₁, ..., xₙ}` (i.e., `sr.extraConstraintVars = ∅`), literal `(6')` (`∀ x_i. φ` unsatisfiable)
directly suffices alongside `RhsConstraintVarsClosed` and `x_i ∉ Var(t_j)` (`j ≠ i`). -/
theorem theorem_teiri3_repaired_no_extra_vars {R : LCTRS Sig Var} (sr : SingletonRule Sig Var)
    (i : Fin (Sig.arity sr.sym)) (l : ℕ)
    (hsort : Sig.argSort sr.sym i = .theory (.bv l))
    (hno_extra : sr.extraConstraintVars = ∅)
    (hClosed : sr.RhsConstraintVarsClosed)
    (hno_xi : ∀ j : Fin (Sig.arity sr.sym), j ≠ i →
      (⟨Sig.argSort sr.sym j, sr.lhsVars j⟩ : Σ s, Var s) ∈ sr.constraintLiftedVars →
      (⟨Sig.argSort sr.sym i, sr.lhsVars i⟩ : Σ s, Var s) ∉ (sr.rhsArgs j).vars)
    (hlit : sr.LiteralTeiri3Hyp i l hsort) :
    ChainFree R sr.toDPProblem := by
  obtain ⟨hl, hpres, c, ti, hti, hstep_ti, hunsat⟩ := hlit
  apply theorem_teiri3_repaired sr i l hsort
  refine ⟨hl, hpres, hClosed, hno_xi, c, ti, hti, hstep_ti, ?_⟩
  rintro ⟨σ, hσ⟩
  refine hunsat ⟨σ, fun b => ?_⟩
  obtain ⟨σ', hσ'_out, hσ'_ev⟩ := hσ b
  rw [← hσ'_ev]
  apply TheoryTerm.eval_congr
  intro p _
  have hnot : p ∉ sr.extraConstraintVars := by rw [hno_extra]; exact False.elim
  exact (hσ'_out p hnot).symm

/-- **Definition 1** (`main.tex:717-721`): The *singleton self-loop removal processor* `Proc_SSR`
returns `{∅}` whenever the DP problem `P` is a singleton `{sr.toDP}` satisfying the repaired
hypotheses of Theorem 3 (`RepairedTeiri2Hyp`) or Theorem 4 (`RepairedTeiri3Hyp`), and returns
`{P}` otherwise. -/
noncomputable def procSSR : DPProcessor Sig Var := fun P =>
  let _ := Classical.dec
  if ∃ (sr : SingletonRule Sig Var) (i : Fin (Sig.arity sr.sym)) (l : ℕ)
      (hsort : Sig.argSort sr.sym i = .theory (.bv l)),
      P = sr.toDPProblem ∧
      (sr.RepairedTeiri2Hyp i l hsort ∨ sr.RepairedTeiri3Hyp i l hsort) then
    {∅}
  else
    {P}

/-- `procSSR` returns `{∅}` whenever `P = sr.toDPProblem` satisfies `RepairedTeiri2Hyp`. -/
theorem procSSR_eq_empty_of_teiri2 {sr : SingletonRule Sig Var}
    {i : Fin (Sig.arity sr.sym)} {l : ℕ}
    {hsort : Sig.argSort sr.sym i = .theory (.bv l)}
    (h : sr.RepairedTeiri2Hyp i l hsort) :
    procSSR (Sig := Sig) (Var := Var) sr.toDPProblem = {∅} := by
  unfold procSSR
  simp only [show ∃ (sr' : SingletonRule Sig Var) (i' : Fin (Sig.arity sr'.sym)) (l' : ℕ)
      (hsort' : Sig.argSort sr'.sym i' = .theory (.bv l')),
      sr.toDPProblem = sr'.toDPProblem ∧
      (sr'.RepairedTeiri2Hyp i' l' hsort' ∨ sr'.RepairedTeiri3Hyp i' l' hsort') from
    ⟨sr, i, l, hsort, rfl, Or.inl h⟩, ↓reduceIte]

/-- `procSSR` returns `{∅}` whenever `P = sr.toDPProblem` satisfies `RepairedTeiri3Hyp`. -/
theorem procSSR_eq_empty_of_teiri3 {sr : SingletonRule Sig Var}
    {i : Fin (Sig.arity sr.sym)} {l : ℕ}
    {hsort : Sig.argSort sr.sym i = .theory (.bv l)}
    (h : sr.RepairedTeiri3Hyp i l hsort) :
    procSSR (Sig := Sig) (Var := Var) sr.toDPProblem = {∅} := by
  unfold procSSR
  simp only [show ∃ (sr' : SingletonRule Sig Var) (i' : Fin (Sig.arity sr'.sym)) (l' : ℕ)
      (hsort' : Sig.argSort sr'.sym i' = .theory (.bv l')),
      sr.toDPProblem = sr'.toDPProblem ∧
      (sr'.RepairedTeiri2Hyp i' l' hsort' ∨ sr'.RepairedTeiri3Hyp i' l' hsort') from
    ⟨sr, i, l, hsort, rfl, Or.inr h⟩, ↓reduceIte]

/-- **Soundness of `Proc_SSR`** (`main.tex:722`): the singleton self-loop removal processor
`procSSR` is a sound DP processor for every BV-LCTRS `R`. -/
theorem procSSR_isSound (R : LCTRS Sig Var) :
    (procSSR (Sig := Sig) (Var := Var)).IsSound R := by
  rw [DPProcessor.isSound_iff]
  intro P hsub
  unfold procSSR at hsub
  split_ifs at hsub with hex
  · obtain ⟨sr, i, l, hsort, rfl, h2 | h3⟩ := hex
    · exact theorem_teiri2_repaired sr i l hsort h2
    · exact theorem_teiri3_repaired sr i l hsort h3
  · exact hsub P rfl

end MainSelfLoopTheorems

end Papers.arxiv_2307_14094

end
