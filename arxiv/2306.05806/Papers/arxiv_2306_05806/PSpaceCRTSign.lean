module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Foundations.NumberTheory.PrimeWindowSign
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.SignParameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Space Exact Integer Sign from Modular Residues

This module proves that given any `ComputableInPolySpace` modular residue oracle `res (w, p)`
matching an integer `X w` modulo every prime `L w < p ≤ cutoff (m w) (L w)` (with
`|X w| ≤ 2 ^ m w`), the exact sign of `X w` (`0` for `X = 0`, `1` for `X < 0`, `2` for `X > 0`) is
computable in polynomial space (`ComputableInPolySpace`).

## Main definitions

* `isPrimeNat`: polynomial-space trial-division primality test.
* `cofactorMod`, `crtCoeffNat`, `dyadicNum`, `polySpaceSign`: four-fold CRT doubling sign
  recovery algorithm.

## Main results

* `polySpaceSign_spec`: exact sign correctness via `Cslib.PrimeWindowSign`.
* `polySpaceSign_polySpace`: `ComputableInPolySpace` certificate.
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM Cslib Cslib.PrimeWindowSign

private theorem length_encBool_eq' (b : Bool) : (encBool b).length = 1 := by
  cases b <;> rfl

private theorem binary_eq'' {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) encIn encBool :=
  ComputableInPolyTime.decide_eq' hf hg

/-- Trial-division primality test computable in `PolySpace` on binary integers. -/
@[expose] def isPrimeNat (p : ℕ) : Bool :=
  decide (2 ≤ p) && p.fold (fun d _ acc => if 2 ≤ d && p % d = 0 then false else acc) true

private theorem isPrimeNat_eq_decide (p : ℕ) : isPrimeNat p = decide p.Prime := by
  have hfold : ∀ k (hk : k ≤ p),
      k.fold (fun d _ acc => if 2 ≤ d && p % d = 0 then false else acc) true = true ↔
        ∀ d, 2 ≤ d → d < k → ¬ d ∣ p := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.fold_succ]
      by_cases hdiv : 2 ≤ k ∧ p % k = 0
      · have hcond : (decide (2 ≤ k) && decide (p % k = 0)) = true := by
          simp [hdiv.1, hdiv.2]
        simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨k, hdiv.1, by omega, Nat.dvd_of_mod_eq_zero hdiv.2⟩
      · have hcond : (decide (2 ≤ k) && decide (p % k = 0)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          tauto
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
        constructor
        · intro h d hd2 hdk
          by_cases hdk' : d < k
          · exact h d hd2 hdk'
          · have hdeq : d = k := by omega
            subst hdeq
            intro hdvd
            exact hdiv ⟨hd2, Nat.mod_eq_zero_of_dvd hdvd⟩
        · intro h d hd2 hdk
          exact h d hd2 (by omega)
  apply Bool.eq_iff_iff.mpr
  rw [isPrimeNat, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hfold p le_rfl,
    Nat.prime_def_lt']

private theorem isPrimeNat_polySpace : ComputableInPolySpace isPrimeNat encNat encBool := by
  let encS := encPair encNat (encPair encNat encBool)
  have hstep : ComputableInPolySpace
      (fun r : ℕ × ℕ × Bool => if 2 ≤ r.2.1 && r.1 % r.2.1 = 0 then false else r.2.2)
      encS encBool := by
    have hp : ComputableInPolyTime (fun r : ℕ × ℕ × Bool => r.1) encS encNat :=
      ComputableInPolyTime.fst _ _
    have hd : ComputableInPolyTime (fun r : ℕ × ℕ × Bool => r.2.1) encS encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hacc : ComputableInPolyTime (fun r : ℕ × ℕ × Bool => r.2.2) encS encBool :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolySpace.of_polyTime
      ((ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_le' (.const 2) hd)
          (binary_eq'' (ComputableInPolyTime.binary_mod' hp hd) (.const 0))).ite
        (.const false) hacc)
  have hfold := ComputableInPolySpace.natFold
    (step := fun (p : ℕ) d acc => if 2 ≤ d && p % d = 0 then false else acc)
    (init := fun _ => true) (count := id) (bound := fun _ => 1)
    .id' (ComputableInPolySpace.of_polyTime (.const true)) hstep
    (PolyBounded.const 1)
    (fun _ _ _ => by rw [length_encBool_eq'])
  exact (ComputableInPolySpace.of_polyTime ComputableInPolyTime.bool_and).comp
    ((ComputableInPolySpace.of_polyTime
      (ComputableInPolyTime.binary_le' (.const 2) .id')).prod hfold)

/-- CRT cofactor `∏_{L < q ≤ Y, q prime, q ≠ p} q mod p`. -/
@[expose] def cofactorMod (Y L p : ℕ) : ℕ :=
  if p = 0 then 0
  else
    (Y + 1).fold (fun q _ acc =>
      if L < q && q ≠ p && isPrimeNat q then (acc * (q % p)) % p else acc) (1 % p)

private theorem cofactorMod_modEq (m L : ℕ) (p : primes m L) :
    (cofactorMod (cutoff m L) L p.1 : ℤ) ≡ crtCofactor (modulus m L) p [ZMOD modulus m L p] := by
  have hp : p.1.Prime := PrimeWindowSign.prime m L p
  have hp_pos : 0 < p.1 := hp.pos
  have : NeZero p.1 := ⟨hp_pos.ne'⟩
  have hfold : ∀ k (hk : k ≤ cutoff m L + 1),
      ((k.fold (fun q _ acc =>
          if L < q && q ≠ p.1 && isPrimeNat q then (acc * (q % p.1)) % p.1 else acc) (1 % p.1) :
          ℕ) : ZMod p.1) =
        ∏ q ∈ (Finset.range k).filter (fun q => L < q ∧ q ≠ p.1 ∧ q.Prime), (q : ZMod p.1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.fold_succ]
      by_cases hc : L < k ∧ k ≠ p.1 ∧ k.Prime
      · have hcond : (decide (L < k) && decide (k ≠ p.1) && isPrimeNat k) = true := by
          simp [isPrimeNat_eq_decide, hc.1, hc.2.1, hc.2.2]
        simp only [hcond, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih (by omega)]
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left_iff.mpr fun h => absurd hc h,
          Finset.prod_insert (by simp), mul_comm]
      · have hcond : (decide (L < k) && decide (k ≠ p.1) && isPrimeNat k) = false := by
          rw [isPrimeNat_eq_decide, Bool.and_eq_false_iff, Bool.and_eq_false_iff,
            decide_eq_false_iff_not, decide_eq_false_iff_not, decide_eq_false_iff_not]
          tauto
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right_iff.mpr fun h => absurd h hc]
  have hfull := hfold (cutoff m L + 1) le_rfl
  have hset :
      (Finset.range (cutoff m L + 1)).filter (fun q => L < q ∧ q ≠ p.1 ∧ q.Prime) =
        (primes m L).erase p.1 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, primes,
      Nat.mem_primesLE_sdiff_primesLE_iff]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h3, h4, h2, Nat.le_of_lt_succ h1⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨Nat.lt_succ_of_le h4, h3, h1, h2⟩⟩
  rw [hset] at hfull
  have hprod_eq :
      (∏ q ∈ (primes m L).erase p.1, (q : ZMod p.1)) =
        (crtCofactor (modulus m L) p : ZMod p.1) := by
    unfold crtCofactor
    rw [Int.cast_prod]
    symm
    refine Finset.prod_bij (fun (q : primes m L) _ => q.1) ?_ ?_ ?_ ?_
    · intro q hq
      have hne : q ≠ p := (Finset.mem_erase.mp hq).1
      exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), q.2⟩
    · intro q₁ _ q₂ _ heq; exact Subtype.ext heq
    · intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      exact ⟨⟨q, hmem⟩, Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
    · intro q _
      simp [modulus]
  rw [hprod_eq] at hfull
  have heq_cof : ((cofactorMod (cutoff m L) L p.1 : ℕ) : ZMod p.1) =
      (crtCofactor (modulus m L) p : ZMod p.1) := by
    simpa [cofactorMod, hp_pos.ne'] using hfull
  rw [modulus, ← ZMod.intCast_eq_intCast_iff]
  simpa using heq_cof

private theorem cofactorMod_polySpace :
    ComputableInPolySpace (fun t : (ℕ × ℕ) × ℕ => cofactorMod t.1.1 t.1.2 t.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
  let encT := encPair (encPair encNat encNat) encNat
  have hY : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.1) encT encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hL : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.2) encT encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hP : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.2) encT encNat :=
    ComputableInPolyTime.snd _ _
  let encS := encPair encT (encPair encNat encNat)
  have hstep : ComputableInPolySpace
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        if r.1.2 = 0 then 0
        else if r.1.1.2 < r.2.1 && r.2.1 ≠ r.1.2 && isPrimeNat r.2.1 then
          (r.2.2 * (r.2.1 % r.1.2)) % r.1.2
        else r.2.2) encS encNat := by
    have ht : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ × ℕ => r.1) encS encT :=
      ComputableInPolyTime.fst _ _
    have hq : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ × ℕ => r.2.1) encS encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hacc : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ × ℕ => r.2.2) encS encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hcond : ComputableInPolySpace
        (fun r : ((ℕ × ℕ) × ℕ) × ℕ × ℕ =>
          decide (r.1.1.2 < r.2.1) && decide (r.2.1 ≠ r.1.2) && isPrimeNat r.2.1) encS encBool := by
      have h1 : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × ℕ) × ℕ × ℕ => decide (r.1.1.2 < r.2.1) && decide (r.2.1 ≠ r.1.2))
          encS encBool :=
        ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_lt' (hL.comp ht) hq)
          (ComputableInPolyTime.bool_not.comp (binary_eq'' hq (hP.comp ht)))
      exact (ComputableInPolySpace.of_polyTime ComputableInPolyTime.bool_and).comp
        ((ComputableInPolySpace.of_polyTime h1).prod
          (isPrimeNat_polySpace.comp (ComputableInPolySpace.of_polyTime hq)))
    have hmul : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × ℕ) × ℕ × ℕ => (r.2.2 * (r.2.1 % r.1.2)) % r.1.2) encS encNat :=
      ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul.comp
          (hacc.prod (ComputableInPolyTime.binary_mod' hq (hP.comp ht)))) (hP.comp ht)
    have hinner := hcond.ite (ComputableInPolySpace.of_polyTime hmul)
      (ComputableInPolySpace.of_polyTime hacc)
    have hp0s := ComputableInPolySpace.of_polyTime (binary_eq'' (hP.comp ht) (.const 0))
    exact (hp0s.ite (ComputableInPolySpace.of_polyTime (.const 0)) hinner).congr fun r => by simp
  have hfold := (ComputableInPolySpace.natFold_spec
    (step := fun (t : (ℕ × ℕ) × ℕ) q acc =>
      if t.2 = 0 then 0
      else if t.1.2 < q && q ≠ t.2 && isPrimeNat q then (acc * (q % t.2)) % t.2 else acc)
    (init := fun t => 1 % t.2) (count := fun t => t.1.1 + 1)
    (bound := fun t => (encNat t.2).length + 2)
    (ComputableInPolyTime.binary_add' hY (.const 1))
    (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.binary_mod' (.const 1) hP))
    hstep
    (fun t _ acc => acc ≤ max 1 t.2)
    (fun t => by
      by_cases hp0 : t.2 = 0
      · simp [hp0]
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le.trans (le_max_right _ _))
    (fun t _ acc _ hle => by
      split_ifs with hp0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le.trans (le_max_right _ _)
      · exact hle)
    (hP.polyBounded_length.add (PolyBounded.const 2))
    (fun t _ acc _ hle => by
      have hm : (encNat (max 1 t.2)).length ≤ (encNat t.2).length + 1 := by
        by_cases h0 : t.2 = 0
        · rw [h0]; change (encNat 1).length ≤ (encNat 0).length + 1
          rw [length_encNat_eq_size, length_encNat_eq_size]; decide
        · have : max 1 t.2 = t.2 := max_eq_right (Nat.pos_of_ne_zero h0)
          rw [this]; omega
      exact (length_encNat_mono hle).trans (by omega))).1
  have hp0 := ComputableInPolySpace.of_polyTime (binary_eq'' hP (.const 0))
  exact (hp0.ite (ComputableInPolySpace.of_polyTime (.const 0)) hfold).congr fun t => by
    by_cases ht0 : t.2 = 0
    · simp [cofactorMod, ht0]
    · simp only [decide_eq_true_eq, ht0, ↓reduceIte, cofactorMod]

attribute [local irreducible] isPrimeNat cofactorMod

/-- Weighted CRT residue `c_k(p) ∈ {0, ..., p - 1}` for doubling index `k` and prime `p`. -/
@[expose] def crtCoeffNat (Y L : ℕ) (res : ℕ → ℕ) (k p : ℕ) : ℕ :=
  ((powMod p 2 k * (res p % p)) % p * powMod p (cofactorMod Y L p) (p - 2)) % p

/-- Dyadic numerator `n ∈ {0, ..., 2^B - 1}` matching `2^B * crtCircleApprox`. -/
@[expose] def dyadicNum (Y L twoPowB : ℕ) (res : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Y + 1).fold (fun p _ acc =>
    if L < p && isPrimeNat p then
      (acc + (twoPowB * crtCoeffNat Y L res k p) / p) % twoPowB
    else acc) 0

/-- Exact sign recovery in `PolySpace`: returns `0` for `X = 0`, `1` for `X < 0`, `2` for `X > 0`.
-/
@[expose] def polySpaceSign (m L : ℕ) (res : ℕ → ℕ) : ℕ :=
  let Y := cutoff m L
  let B := Y.size + 10
  let twoPowB := 2 ^ B
  let K := Y * Y.size + 1
  (K + 1).fold (fun k _ acc =>
    if acc ≠ 0 then acc
    else
      let d := dyadicNum Y L twoPowB res k
      if twoPowB ≤ 8 * d && 8 * d ≤ 7 * twoPowB then
        if 2 * d < twoPowB then 2 else 1
      else 0) 0

private theorem crtCoeffNat_modEq (m L : ℕ) (res : ℕ → ℕ) (X : ℤ)
    (hres : ∀ p ∈ primes m L, (res p : ℤ) ≡ X [ZMOD (p : ℤ)])
    (k : ℕ) (p : primes m L) :
    (crtCoeffNat (cutoff m L) L res k p.1 : ℤ) * crtCofactor (modulus m L) p ≡
      (2 : ℤ) ^ k * X [ZMOD modulus m L p] := by
  have hp : p.1.Prime := PrimeWindowSign.prime m L p
  have hp_pos : 0 < p.1 := hp.pos
  have hp2 : 2 ≤ p.1 := hp.two_le
  have : Fact p.1.Prime := ⟨hp⟩
  rw [modulus, ← ZMod.intCast_eq_intCast_iff]
  have hcof_eq : (crtCofactor (modulus m L) p : ZMod p.1) =
      (cofactorMod (cutoff m L) L p.1 : ZMod p.1) := by
    have h := (cofactorMod_modEq m L p).symm
    rw [modulus, ← ZMod.intCast_eq_intCast_iff] at h
    simpa using h
  have hcof_ne : (cofactorMod (cutoff m L) L p.1 : ZMod p.1) ≠ 0 := by
    rw [← hcof_eq, crtCofactor, Int.cast_prod]
    refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqp : q.1.Prime := PrimeWindowSign.prime m L q
    have hndvd : ¬ p.1 ∣ q.1 := by
      intro hd
      rcases hqp.eq_one_or_self_of_dvd p.1 hd with h1 | h2
      · exact hp.ne_one h1
      · exact hne (Subtype.ext h2.symm)
    rw [modulus, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hndvd
  have hinv : ((powMod p.1 (cofactorMod (cutoff m L) L p.1) (p.1 - 2) : ℕ) : ZMod p.1) *
      (cofactorMod (cutoff m L) L p.1 : ZMod p.1) = 1 := by
    rw [powMod_of_ne_zero hp_pos.ne', ZMod.natCast_mod,
      Nat.cast_pow, ← pow_succ, show p.1 - 2 + 1 = p.1 - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hcof_ne
  have hpow2 : ((powMod p.1 2 k : ℕ) : ZMod p.1) = (2 : ZMod p.1) ^ k := by
    rw [powMod_of_ne_zero hp_pos.ne', ZMod.natCast_mod, Nat.cast_pow]
    rfl
  have hres_z : ((res p.1 : ℕ) : ZMod p.1) = (X : ZMod p.1) := by
    have h := hres p.1 p.2
    rw [← ZMod.intCast_eq_intCast_iff] at h
    simpa using h
  unfold crtCoeffNat
  push_cast
  rw [hpow2, hres_z, hcof_eq, mul_assoc, hinv, mul_one]

private theorem dyadicNum_div_eq_crtCircleApprox (m L B : ℕ) (res : ℕ → ℕ) (k : ℕ) :
    (dyadicNum (cutoff m L) L (2 ^ B) res k : ℚ) / (2 : ℚ) ^ B =
      crtCircleApprox (modulus m L) B (fun p => (crtCoeffNat (cutoff m L) L res k p.1 : ℤ)) := by
  set Y := cutoff m L
  have hfold : ∀ t (ht : t ≤ Y + 1),
      (t.fold (fun p _ acc =>
        if L < p && isPrimeNat p then
          (acc + (2 ^ B * crtCoeffNat Y L res k p) / p) % 2 ^ B
        else acc) 0 : ℕ) =
      (∑ p ∈ (Finset.range t).filter (fun p => L < p ∧ p.Prime),
        (2 ^ B * crtCoeffNat Y L res k p) / p) % 2 ^ B := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.fold_succ, Finset.range_add_one, Finset.filter_insert]
      by_cases hc : L < t ∧ t.Prime
      · have hcond : (decide (L < t) && isPrimeNat t) = true := by
          simp [isPrimeNat_eq_decide, hc.1, hc.2]
        have hnotmem : t ∉ (Finset.range t).filter (fun p => L < p ∧ p.Prime) := by
          simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and,
            not_false_eq_true]
        rw [ite_eq_left_iff.mpr fun h => absurd hc h, Finset.sum_insert hnotmem]
        simp only [hcond, ↓reduceIte, ih (by omega)]
        rw [Nat.add_comm ((2 ^ B * crtCoeffNat Y L res k t) / t), Nat.mod_add_mod]
      · have hcond : (decide (L < t) && isPrimeNat t) = false := by
          rw [isPrimeNat_eq_decide, Bool.and_eq_false_iff, decide_eq_false_iff_not,
            decide_eq_false_iff_not]
          tauto
        rw [ite_eq_right_iff.mpr fun h => absurd h hc]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
  have hfull := hfold (Y + 1) le_rfl
  have hset : (Finset.range (Y + 1)).filter (fun p => L < p ∧ p.Prime) = primes m L := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, primes, Nat.mem_primesLE_sdiff_primesLE_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2, Nat.le_of_lt_succ h1⟩,
      fun ⟨h1, h2, h3⟩ => ⟨Nat.lt_succ_of_le h3, h2, h1⟩⟩
  rw [hset] at hfull
  have hnum_eq :
      dyadicSumNumerator B (fun p : primes m L =>
        ((crtCoeffNat Y L res k p.1 : ℤ) : ℚ) / (modulus m L p : ℚ)) =
      ((∑ p ∈ primes m L, (2 ^ B * crtCoeffNat Y L res k p) / p : ℕ) : ℤ) := by
    unfold dyadicSumNumerator
    rw [Nat.cast_sum, ← Finset.sum_coe_sort (primes m L)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp_pos : (0 : ℚ) < (p.1 : ℚ) := by exact_mod_cast (PrimeWindowSign.prime m L p).pos
    have hq_eq : (2 : ℚ) ^ B * (((crtCoeffNat Y L res k p.1 : ℤ) : ℚ) / (modulus m L p : ℚ)) =
        ((2 ^ B * crtCoeffNat Y L res k p.1 : ℕ) : ℚ) / (p.1 : ℚ) := by
      simp [modulus, mul_div_assoc]
    rw [hq_eq, Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self (2 ^ B * crtCoeffNat Y L res k p.1) p.1
    · rw [div_lt_iff₀ hp_pos]
      have hlt : 2 ^ B * crtCoeffNat Y L res k p.1 <
          ((2 ^ B * crtCoeffNat Y L res k p.1) / p.1 + 1) * p.1 := by
        have := Nat.div_add_mod (2 ^ B * crtCoeffNat Y L res k p.1) p.1
        have hm := Nat.mod_lt (2 ^ B * crtCoeffNat Y L res k p.1)
          (PrimeWindowSign.prime m L p).pos
        nlinarith
      exact_mod_cast hlt
  unfold crtCircleApprox dyadicCircleApprox
  rw [hnum_eq, dyadicNum, hfull]
  congr 1

/-- **Exact Sign Correctness**: for `|X| ≤ 2^m` and any residue oracle matching `X mod p` on primes
`L < p ≤ cutoff m L`, `polySpaceSign m L res` equals `2` iff `0 < X`, `1` iff `X < 0`, and `0` iff
`X = 0`. -/
theorem polySpaceSign_spec (m L : ℕ) (res : ℕ → ℕ) (X : ℤ) (hbound : |X| ≤ (2 : ℤ) ^ m)
    (hres : ∀ p ∈ primes m L, (res p : ℤ) ≡ X [ZMOD (p : ℤ)]) :
    (polySpaceSign m L res = 2 ↔ 0 < X) ∧
    (polySpaceSign m L res = 1 ↔ X < 0) ∧
    (polySpaceSign m L res = 0 ↔ X = 0) := by
  set Y := cutoff m L
  set B := Y.size + 10
  set K := Y * Y.size + 1
  let c : ℕ → primes m L → ℤ := fun k p => (crtCoeffNat Y L res k p.1 : ℤ)
  let w : ℕ → ℚ := fun k => crtCircleApprox (modulus m L) B (c k)
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  have hflag_iff : ∀ k,
      (2 ^ B ≤ 8 * dyadicNum Y L (2 ^ B) res k ∧ 8 * dyadicNum Y L (2 ^ B) res k ≤ 7 * 2 ^ B) ↔
        CircleFlag (1 / 8) (w k) := by
    intro k
    have hw : w k = (dyadicNum Y L (2 ^ B) res k : ℚ) / (2 : ℚ) ^ B :=
      (dyadicNum_div_eq_crtCircleApprox m L B res k).symm
    rw [CircleFlag, hw]
    constructor
    · rintro ⟨h1, h2⟩
      have h1q : (2 : ℚ) ^ B ≤ 8 * (dyadicNum Y L (2 ^ B) res k : ℚ) := by exact_mod_cast h1
      have h2q : 8 * (dyadicNum Y L (2 ^ B) res k : ℚ) ≤ 7 * (2 : ℚ) ^ B := by exact_mod_cast h2
      constructor <;> [rw [le_div_iff₀ h2pos]; rw [div_le_iff₀ h2pos]] <;> linarith
    · rintro ⟨h1, h2⟩
      rw [le_div_iff₀ h2pos] at h1
      rw [div_le_iff₀ h2pos] at h2
      constructor
      · exact_mod_cast (by linarith : (2 : ℚ) ^ B ≤ 8 * (dyadicNum Y L (2 ^ B) res k : ℚ))
      · exact_mod_cast (by linarith : 8 * (dyadicNum Y L (2 ^ B) res k : ℚ) ≤ 7 * (2 : ℚ) ^ B)
  have hhalf_iff : ∀ k, 2 * dyadicNum Y L (2 ^ B) res k < 2 ^ B ↔ w k < 1 / 2 := by
    intro k
    have hw : w k = (dyadicNum Y L (2 ^ B) res k : ℚ) / (2 : ℚ) ^ B :=
      (dyadicNum_div_eq_crtCircleApprox m L B res k).symm
    rw [hw, div_lt_iff₀ h2pos]
    constructor
    · intro h
      have hq : 2 * (dyadicNum Y L (2 ^ B) res k : ℚ) < (2 : ℚ) ^ B := by exact_mod_cast h
      linarith
    · intro h
      exact_mod_cast (by linarith : 2 * (dyadicNum Y L (2 ^ B) res k : ℚ) < (2 : ℚ) ^ B)
  let stepFn : ℕ → ℕ → ℕ := fun k acc =>
    if acc ≠ 0 then acc
    else
      let d := dyadicNum Y L (2 ^ B) res k
      if 2 ^ B ≤ 8 * d && 8 * d ≤ 7 * 2 ^ B then
        if 2 * d < 2 ^ B then 2 else 1
      else 0
  have hfold_zero : ∀ t : ℕ, (∀ j < t, ¬ CircleFlag (1 / 8) (w j)) →
      t.fold (fun k _ acc => stepFn k acc) 0 = 0 := by
    intro t ht
    induction t with
    | zero => exact Nat.fold_zero _ _
    | succ t ih =>
      rw [Nat.fold_succ, ih (fun j hj => ht j (by omega))]
      have hnf : ¬ CircleFlag (1 / 8) (w t) := ht t (by omega)
      have hcond : (decide (2 ^ B ≤ 8 * dyadicNum Y L (2 ^ B) res t) &&
          decide (8 * dyadicNum Y L (2 ^ B) res t ≤ 7 * 2 ^ B)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra h
        push Not at h
        exact hnf ((hflag_iff t).mp h)
      simp only [stepFn, ne_eq, not_true_eq_false, ↓reduceIte, hcond, Bool.false_eq_true]
  have hfold_sticky : ∀ (t : ℕ) {v : ℕ}, v ≠ 0 →
      t.fold (fun k _ acc => stepFn k acc) 0 = v →
      ∀ (u : ℕ), t ≤ u → u.fold (fun k _ acc => stepFn k acc) 0 = v := by
    intro t v hv htv u hu
    induction u with
    | zero =>
      have ht0 : t = 0 := by omega
      subst ht0
      exact htv
    | succ u ih =>
      by_cases htu : t ≤ u
      · rw [Nat.fold_succ, ih htu]; simp [stepFn, hv]
      · have hu1 : u + 1 = t := by omega
        rw [hu1]
        exact htv
  by_cases hX0 : X = 0
  · subst hX0
    have hnf : ∀ j, ¬ CircleFlag (1 / 8) (w j) := fun j =>
      not_flag_zero_of_coefficients m L (c j) (fun p => by
        simpa using crtCoeffNat_modEq m L res 0 hres j p)
    have hval : polySpaceSign m L res = 0 := hfold_zero (K + 1) (fun j _ => hnf j)
    rw [hval]
    simp
  · obtain ⟨k₀, hk₀K, ⟨hf0, hfirst⟩, hpos_iff, _⟩ :=
      firstCircleFlag_sign_of_coefficients m L c X hbound hX0
        (fun k _ p => crtCoeffNat_modEq m L res X hres k p)
    have hbefore : k₀.fold (fun k _ acc => stepFn k acc) 0 = 0 :=
      hfold_zero k₀ hfirst
    have hcond0 : (decide (2 ^ B ≤ 8 * dyadicNum Y L (2 ^ B) res k₀) &&
        decide (8 * dyadicNum Y L (2 ^ B) res k₀ ≤ 7 * 2 ^ B)) = true := by
      have h := (hflag_iff k₀).mpr hf0
      simp [h.1, h.2]
    have hat : (k₀ + 1).fold (fun k _ acc => stepFn k acc) 0 =
        if 2 * dyadicNum Y L (2 ^ B) res k₀ < 2 ^ B then 2 else 1 := by
      rw [Nat.fold_succ, hbefore]
      simp only [stepFn, ne_eq, not_true_eq_false, ↓reduceIte, hcond0]
    have hne0 : (if 2 * dyadicNum Y L (2 ^ B) res k₀ < 2 ^ B then 2 else 1) ≠ 0 := by
      split_ifs <;> omega
    have hk₀K' : k₀ ≤ Y * Y.size + 1 := hk₀K
    have hfinal : polySpaceSign m L res =
        if 2 * dyadicNum Y L (2 ^ B) res k₀ < 2 ^ B then 2 else 1 :=
      hfold_sticky (k₀ + 1) hne0 hat (K + 1) (by omega)
    rw [hfinal]
    by_cases hlt : 2 * dyadicNum Y L (2 ^ B) res k₀ < 2 ^ B
    · have hXpos : 0 < X := hpos_iff.mpr ((hhalf_iff k₀).mp hlt)
      simp only [hlt, ↓reduceIte]
      refine ⟨by simp [hXpos], by simp [show ¬ X < 0 by omega], by simp [hX0]⟩
    · have hnotpos : ¬ 0 < X := fun h => hlt ((hhalf_iff k₀).mpr (hpos_iff.mp h))
      have hXneg : X < 0 := by omega
      simp only [hlt, ↓reduceIte]
      refine ⟨by simp [hnotpos], by simp [hXneg], by simp [hX0]⟩

private theorem dyadicNum_polySpace {α : Type} [Inhabited α] {encIn : α ↪ List Bool}
    {m L : α → ℕ} {res : α × ℕ → ℕ}
    (hm : ComputableInPolyTime m encIn encNat)
    (hL : ComputableInPolyTime L encIn encNat)
    (hres : ComputableInPolySpace res (encPair encIn encNat) encNat) :
    ComputableInPolySpace
      (fun q : α × ℕ =>
        dyadicNum (cutoff (m q.1) (L q.1)) (L q.1) (2 ^ ((cutoff (m q.1) (L q.1)).size + 10))
          (fun p => res (q.1, p)) q.2)
      (encPair encIn encNat) encNat := by
  have hY : ComputableInPolyTime (fun w => cutoff (m w) (L w)) encIn encNat :=
    cutoff_polyTime hm hL
  have hB : ComputableInPolyTime (fun w => (cutoff (m w) (L w)).size + 10) encIn encUnary :=
    precision_polyTime hm hL
  have h2B : ComputableInPolyTime (fun w => 2 ^ ((cutoff (m w) (L w)).size + 10)) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hB
  let encWK := encPair encIn encNat
  let encS := encPair encWK (encPair encNat encNat)
  have hw : ComputableInPolyTime (fun r : (α × ℕ) × ℕ × ℕ => r.1.1) encS encIn :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun r : (α × ℕ) × ℕ × ℕ => r.1.2) encS encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun r : (α × ℕ) × ℕ × ℕ => r.2.1) encS encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hacc : ComputableInPolyTime (fun r : (α × ℕ) × ℕ × ℕ => r.2.2) encS encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hYs := hY.comp hw
  have hLs := hL.comp hw
  have h2Bs := h2B.comp hw
  have hcond : ComputableInPolySpace
      (fun r : (α × ℕ) × ℕ × ℕ => decide (L r.1.1 < r.2.1) && isPrimeNat r.2.1) encS encBool :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.bool_and).comp
      ((ComputableInPolySpace.of_polyTime (ComputableInPolyTime.binary_lt' hLs hp)).prod
        (isPrimeNat_polySpace.comp (ComputableInPolySpace.of_polyTime hp)))
  have hpow2 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ × ℕ => powMod r.2.1 2 r.1.2)
      encS encNat :=
    computableInPolyTime_powMod hp (.const 2) hk
  have hresMod : ComputableInPolySpace
      (fun r : (α × ℕ) × ℕ × ℕ => res (r.1.1, r.2.1) % r.2.1) encS encNat :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      ((hres.comp (ComputableInPolySpace.of_polyTime (hw.prod hp))).prod
        (ComputableInPolySpace.of_polyTime hp))
  have hcof : ComputableInPolySpace
      (fun r : (α × ℕ) × ℕ × ℕ => cofactorMod (cutoff (m r.1.1) (L r.1.1)) (L r.1.1) r.2.1)
      encS encNat :=
    cofactorMod_polySpace.comp (ComputableInPolySpace.of_polyTime ((hYs.prod hLs).prod hp))
  have hinvCof : ComputableInPolySpace
      (fun r : (α × ℕ) × ℕ × ℕ =>
        powMod r.2.1 (cofactorMod (cutoff (m r.1.1) (L r.1.1)) (L r.1.1) r.2.1) (r.2.1 - 2))
      encS encNat :=
    (ComputableInPolySpace.of_polyTime
      (computableInPolyTime_powMod
        (ComputableInPolyTime.fst _ _)
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp
      ((ComputableInPolySpace.of_polyTime hp).prod
        (hcof.prod (ComputableInPolySpace.of_polyTime
          (ComputableInPolyTime.binary_sub' hp (.const 2)))))
  have hcoeff : ComputableInPolySpace
      (fun r : (α × ℕ) × ℕ × ℕ =>
        crtCoeffNat (cutoff (m r.1.1) (L r.1.1)) (L r.1.1) (fun p => res (r.1.1, p))
          r.1.2 r.2.1)
      encS encNat := by
    unfold crtCoeffNat
    have hleft : ComputableInPolySpace
        (fun r : (α × ℕ) × ℕ × ℕ => (powMod r.2.1 2 r.1.2 * (res (r.1.1, r.2.1) % r.2.1)) % r.2.1)
        encS encNat :=
      (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
        (((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mul).comp
            ((ComputableInPolySpace.of_polyTime hpow2).prod hresMod)).prod
          (ComputableInPolySpace.of_polyTime hp))
    exact (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mul).comp
          (hleft.prod hinvCof)).prod
        (ComputableInPolySpace.of_polyTime hp))
  have hterm : ComputableInPolySpace
      (fun r : (α × ℕ) × ℕ × ℕ =>
        (r.2.2 + (2 ^ ((cutoff (m r.1.1) (L r.1.1)).size + 10) *
          crtCoeffNat (cutoff (m r.1.1) (L r.1.1)) (L r.1.1) (fun p => res (r.1.1, p))
            r.1.2 r.2.1) / r.2.1) % 2 ^ ((cutoff (m r.1.1) (L r.1.1)).size + 10))
      encS encNat :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_add).comp
          ((ComputableInPolySpace.of_polyTime hacc).prod
            ((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_div).comp
              (((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mul).comp
                  ((ComputableInPolySpace.of_polyTime h2Bs).prod hcoeff)).prod
                (ComputableInPolySpace.of_polyTime hp))))).prod
        (ComputableInPolySpace.of_polyTime h2Bs))
  have hstep : ComputableInPolySpace
      (fun r : (α × ℕ) × ℕ × ℕ =>
        if L r.1.1 < r.2.1 && isPrimeNat r.2.1 then
          (r.2.2 + (2 ^ ((cutoff (m r.1.1) (L r.1.1)).size + 10) *
            crtCoeffNat (cutoff (m r.1.1) (L r.1.1)) (L r.1.1) (fun p => res (r.1.1, p))
              r.1.2 r.2.1) / r.2.1) % 2 ^ ((cutoff (m r.1.1) (L r.1.1)).size + 10)
        else r.2.2) encS encNat :=
    (hcond.ite hterm (ComputableInPolySpace.of_polyTime hacc)).congr fun r => by simp
  have hcount : ComputableInPolyTime (fun q : α × ℕ => cutoff (m q.1) (L q.1) + 1) encWK encNat :=
    ComputableInPolyTime.binary_add' (hY.comp (ComputableInPolyTime.fst _ _)) (.const 1)
  have h2Bq : ComputableInPolyTime
      (fun q : α × ℕ => 2 ^ ((cutoff (m q.1) (L q.1)).size + 10)) encWK encNat :=
    h2B.comp (ComputableInPolyTime.fst _ _)
  exact (ComputableInPolySpace.natFold_spec
    (step := fun (q : α × ℕ) p acc =>
      if L q.1 < p && isPrimeNat p then
        (acc + (2 ^ ((cutoff (m q.1) (L q.1)).size + 10) *
          crtCoeffNat (cutoff (m q.1) (L q.1)) (L q.1) (fun r => res (q.1, r)) q.2 p) / p) %
          2 ^ ((cutoff (m q.1) (L q.1)).size + 10)
      else acc)
    (init := fun _ => 0)
    (count := fun q => cutoff (m q.1) (L q.1) + 1)
    (bound := fun q => (encNat (2 ^ ((cutoff (m q.1) (L q.1)).size + 10))).length + 1)
    hcount (ComputableInPolySpace.of_polyTime (.const 0)) hstep
    (fun q _ acc => acc ≤ 2 ^ ((cutoff (m q.1) (L q.1)).size + 10))
    (fun _ => Nat.zero_le _)
    (fun q _ acc _ hle => by
      split_ifs
      · exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
      · exact hle)
    (h2Bq.polyBounded_length.add (PolyBounded.const 1))
    (fun q _ acc _ hle => (length_encNat_mono hle).trans (by omega))).1

attribute [local irreducible] crtCoeffNat dyadicNum

/-- **PSPACE Exact Sign Theorem**: given polynomial-time bounds `m, L` (in `encNat`) and a
polynomial-space residue oracle `res (w, p)`, `polySpaceSign (m w) (L w) (fun p => res (w, p))`
is `ComputableInPolySpace`. -/
theorem polySpaceSign_polySpace {α : Type} [Inhabited α] {encIn : α ↪ List Bool}
    {m L : α → ℕ} {res : α × ℕ → ℕ}
    (hm : ComputableInPolyTime m encIn encNat)
    (hL : ComputableInPolyTime L encIn encNat)
    (hres : ComputableInPolySpace res (encPair encIn encNat) encNat) :
    ComputableInPolySpace
      (fun w : α => polySpaceSign (m w) (L w) (fun p => res (w, p))) encIn encNat := by
  have hB : ComputableInPolyTime (fun w => (cutoff (m w) (L w)).size + 10) encIn encUnary :=
    precision_polyTime hm hL
  have h2B : ComputableInPolyTime (fun w => 2 ^ ((cutoff (m w) (L w)).size + 10)) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hB
  have hK : ComputableInPolyTime
      (fun w => cutoff (m w) (L w) * (cutoff (m w) (L w)).size + 1) encIn encNat :=
    doublingLimit_polyTime hm hL
  have hdyadic := dyadicNum_polySpace hm hL hres
  let encOutS := encPair encIn (encPair encNat encNat)
  have houterStep : ComputableInPolySpace
      (fun r : α × ℕ × ℕ =>
        if r.2.2 ≠ 0 then r.2.2
        else
          let twoPowB := 2 ^ ((cutoff (m r.1) (L r.1)).size + 10)
          let d := dyadicNum (cutoff (m r.1) (L r.1)) (L r.1) twoPowB (fun p => res (r.1, p)) r.2.1
          if twoPowB ≤ 8 * d && 8 * d ≤ 7 * twoPowB then
            if 2 * d < twoPowB then 2 else 1
          else 0) encOutS encNat := by
    have hw : ComputableInPolyTime (fun r : α × ℕ × ℕ => r.1) encOutS encIn :=
      ComputableInPolyTime.fst _ _
    have hk : ComputableInPolyTime (fun r : α × ℕ × ℕ => r.2.1) encOutS encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hacc : ComputableInPolyTime (fun r : α × ℕ × ℕ => r.2.2) encOutS encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have h2Br := h2B.comp hw
    have hd := hdyadic.comp (ComputableInPolySpace.of_polyTime (hw.prod hk))
    have hcheck : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          if p.1 ≤ 8 * p.2 && 8 * p.2 ≤ 7 * p.1 then
            if 2 * p.2 < p.1 then 2 else 1
          else 0) (encPair encNat encNat) encNat := by
      have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat :=
        ComputableInPolyTime.fst _ _
      have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat :=
        ComputableInPolyTime.snd _ _
      have h8d : ComputableInPolyTime (fun p : ℕ × ℕ => 8 * p.2) (encPair encNat encNat) encNat :=
        ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 8).prod h2)
      have h7t : ComputableInPolyTime (fun p : ℕ × ℕ => 7 * p.1) (encPair encNat encNat) encNat :=
        ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 7).prod h1)
      have h2d : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2) (encPair encNat encNat) encNat :=
        ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod h2)
      exact ((ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_le' h1 h8d)
          (ComputableInPolyTime.binary_le' h8d h7t)).ite
        ((ComputableInPolyTime.binary_lt' h2d h1).ite (.const 2) (.const 1)) (.const 0)).of_enc_eq
        fun p => congrArg encNat (by simp)
    have hbranch := (ComputableInPolySpace.of_polyTime hcheck).comp
      ((ComputableInPolySpace.of_polyTime h2Br).prod hd)
    have hne : ComputableInPolyTime (fun r : α × ℕ × ℕ => decide (r.2.2 ≠ 0)) encOutS encBool :=
      ComputableInPolyTime.bool_not.comp (binary_eq'' hacc (.const 0))
    exact ((ComputableInPolySpace.of_polyTime hne).ite
      (ComputableInPolySpace.of_polyTime hacc) hbranch).congr fun r => by
        simp only [decide_eq_true_eq, Function.comp_apply]
  have hmain := (ComputableInPolySpace.natFold_spec
    (step := fun (w : α) k acc =>
      if acc ≠ 0 then acc
      else
        let twoPowB := 2 ^ ((cutoff (m w) (L w)).size + 10)
        let d := dyadicNum (cutoff (m w) (L w)) (L w) twoPowB (fun p => res (w, p)) k
        if twoPowB ≤ 8 * d && 8 * d ≤ 7 * twoPowB then
          if 2 * d < twoPowB then 2 else 1
        else 0)
    (init := fun _ => 0)
    (count := fun w => (cutoff (m w) (L w) * (cutoff (m w) (L w)).size + 1) + 1)
    (bound := fun _ => 2)
    (ComputableInPolyTime.binary_add' hK (.const 1))
    (ComputableInPolySpace.of_polyTime (.const 0))
    houterStep
    (fun _ _ acc => acc ≤ 2)
    (fun _ => Nat.zero_le _)
    (fun _ _ acc _ hle => by dsimp only; split_ifs <;> omega)
    (PolyBounded.const 2)
    (fun _ _ acc _ hle => by
      have h2 : (encNat 2).length = 2 := by rw [length_encNat_eq_size]; decide
      exact (length_encNat_mono hle).trans h2.le)).1
  exact hmain.congr fun w => by
    unfold polySpaceSign
    rfl

end Papers.arxiv_2306_05806
