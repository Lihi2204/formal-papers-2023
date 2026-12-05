module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2304_03988.PolyTimeBitArith
public import Papers.arxiv_2304_03988.PolyTimeSieve

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Pohlig--Hellman Discrete Logarithm and Sergeev Sequence Builder (`arXiv:2304.03988`)

This module formalizes the polynomial-time multi-stack Turing machine (`Turing.FinTM2` via
`Computability.ComputableInPolyTime`) discrete logarithm and raw sequence builder underlying the
explicitness proof in Igor S. Sergeev, *An explicit finite $B_k$-sequence* (`arXiv:2304.03988`):

1. `bitsInvFive`: fixed-width `r`-bit modular inverse of `5` modulo `2 ^ r`.
2. `bitsDLog5`: Pohlig--Hellman base-`5` discrete logarithm modulo `2 ^ r`.
3. `sergeevRawBitLen`: exact binary bit-length `r = 1 + ⌈k log₂ p_n⌉`.
4. `sergeevRawTerm` and `sergeevRawList`: raw sequence `[h_1, ..., h_n]` satisfying
   `p_i ≡ ± 5 ^ h_i (mod 2 ^ r)` and polynomial-time computability under `encodeBinaryNatList`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

namespace Papers.arxiv_2304_03988
open Computability

/-! ### Local `ComputableInPolyTime` combinator helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea id f) : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ b x :: f x) := (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-! ### Fixed-Width Modular Inverse of `5` Modulo `2 ^ r` -/

/-- Fixed-width `r`-bit inverse of `5` modulo `2 ^ r`, computed as
`∏_{t < r - 2} 5 ^ (2 ^ t) % 2 ^ r`. -/
@[expose] def bitsInvFive (r : ℕ) : List Bool :=
  iterUnary (fun q ↦ bitsMulMod q.1.1 q.2 (bitsSqPowMod q.1.1 (toBits q.1.1 5) q.1.2))
    (fun r' ↦ toBits r' 1) r (r - 2)

private abbrev invFiveStep : ((ℕ × ℕ) × List Bool) → List Bool :=
  fun q ↦ bitsMulMod q.1.1 q.2 (bitsSqPowMod q.1.1 (toBits q.1.1 5) q.1.2)
private lemma five_pow_two_pow_mod_eq (m : ℕ) :
    5 ^ (2 ^ m) % 2 ^ (m + 3) = 2 ^ (m + 2) + 1 := by
  induction m with | zero => decide | succ m ih =>
    have hdiv := Nat.div_add_mod (5 ^ (2 ^ m)) (2 ^ (m + 3)); rw [ih] at hdiv
    set q := 5 ^ (2 ^ m) / 2 ^ (m + 3)
    have h5 : 5 ^ (2 ^ m) = 1 + 2 ^ (m + 2) * (1 + 2 * q) := by rw [← hdiv, pow_succ']; ring
    have hp1 : (2 ^ (m + 2)) ^ 2 = 2 ^ (m + 4) * 2 ^ m := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hp2 : 2 * 2 ^ (m + 2) = 2 ^ (m + 3) := by
      rw [show m + 3 = (m + 2) + 1 by omega, pow_add]; ring
    have hp3 : 2 ^ (m + 3) * (2 * q) = 2 ^ (m + 4) * q := by
      rw [show m + 4 = (m + 3) + 1 by omega, pow_add]; ring
    have hexp : 5 ^ (2 ^ (m + 1)) =
        2 ^ (m + 4) * (q + 2 ^ m * (1 + 2 * q) ^ 2) + (2 ^ (m + 3) + 1) := by
      rw [pow_succ, pow_mul, h5, show (1 + 2 ^ (m + 2) * (1 + 2 * q)) ^ 2 =
        1 + 2 * 2 ^ (m + 2) + 2 * 2 ^ (m + 2) * (2 * q) +
        (2 ^ (m + 2)) ^ 2 * (1 + 2 * q) ^ 2 by ring, hp2, hp3, hp1]; ring
    have h1 : 1 < 2 ^ (m + 3) := Nat.one_lt_pow (by omega) (by decide)
    have h24 : 2 ^ (m + 4) = 2 ^ (m + 3) + 2 ^ (m + 3) := by
      rw [show m + 4 = (m + 3) + 1 by omega, pow_add]; ring
    rw [hexp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
private lemma five_pow_two_pow_mod_one (m : ℕ) : 5 ^ (2 ^ m) % 2 ^ (m + 2) = 1 := by
  have hmod : 5 ^ (2 ^ m) % 2 ^ (m + 2) = (5 ^ (2 ^ m) % 2 ^ (m + 3)) % 2 ^ (m + 2) :=
    (Nat.mod_mod_of_dvd _ ⟨2, by rw [pow_succ]⟩).symm
  rw [hmod, five_pow_two_pow_mod_eq]
  rcases m with _ | m <;> [decide; rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]]
private lemma invFive_iter_props (r k : ℕ) :
    (iterUnary invFiveStep (fun r' ↦ toBits r' 1) r k).length = r ∧
    evalBits (iterUnary invFiveStep (fun r' ↦ toBits r' 1) r k) =
      (∏ t ∈ Finset.range k, 5 ^ (2 ^ t)) % 2 ^ r := by
  induction k with | zero => rw [iterUnary_zero]; simp | succ k ih =>
    rw [iterUnary_succ]; dsimp only [invFiveStep]; refine ⟨by simp, ?_⟩
    rw [evalBits_bitsMulMod, ih.2, evalBits_bitsSqPowMod, evalBits_toBits,
      Finset.prod_range_succ, Nat.mod_mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod,
      Nat.mul_mod_mod]

/-- `bitsInvFive r` always has bit-length `r`. -/
@[simp, grind =] theorem length_bitsInvFive (r : ℕ) : (bitsInvFive r).length = r :=
  (invFive_iter_props r (r - 2)).1

/-- Bit-value characterization of `bitsInvFive r`. -/
theorem evalBits_bitsInvFive (r : ℕ) :
    evalBits (bitsInvFive r) = (∏ t ∈ Finset.range (r - 2), 5 ^ (2 ^ t)) % 2 ^ r :=
  (invFive_iter_props r (r - 2)).2

private lemma prod_five_pow_two_pow (k : ℕ) :
    5 * (∏ t ∈ Finset.range k, 5 ^ (2 ^ t)) = 5 ^ (2 ^ k) := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← pow_add, ← two_mul, ← pow_succ']

/-- `evalBits (bitsInvFive r)` is the multiplicative inverse of `5` modulo `2 ^ r`. -/
theorem five_mul_evalBits_bitsInvFive (r : ℕ) :
    (5 * evalBits (bitsInvFive r)) % 2 ^ r = 1 % 2 ^ r := by
  rw [evalBits_bitsInvFive, Nat.mul_mod_mod, prod_five_pow_two_pow]
  rcases r with _ | _ | r <;> [simp; simp;
    simpa [Nat.add_sub_cancel] using five_pow_two_pow_mod_one r]

/-- `bitsInvFive` is computable in polynomial time. -/
theorem computableInPolyTime_bitsInvFive :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) bitsInvFive := by
  let encS := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  have h5 : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    ((pfst.comp pfst).prodMk (pconst 5)).comp computableInPolyTime_toBits
  have hsq : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    ((pfst.comp pfst).prodMk (h5.prodMk (pfst.comp psnd))).comp computableInPolyTime_bitsSqPowMod
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) invFiveStep :=
    ((pfst.comp pfst).prodMk (psnd.prodMk hsq)).comp computableInPolyTime_bitsMulMod
  have hinit : ComputableInPolyTime unaryUnit (id : List Bool → List Bool) (fun r ↦ toBits r 1) :=
    ((computableInPolyTime_id unaryUnit).prodMk (pconst 1)).comp computableInPolyTime_toBits
  refine ((psub (computableInPolyTime_id unaryUnit) (pconst 2)).iterate_unary hinit hstep
    Polynomial.X fun r j _ ↦ ?_).of_eq fun _ ↦ rfl
  rw [(invFive_iter_props r j).1, Polynomial.eval_X, length_unaryUnit]

/-! ### Pohlig--Hellman Discrete Logarithm Modulo `2 ^ r` in Base `5` -/

private abbrev dlogInit : ℕ × List Bool → List Bool :=
  fun p ↦ true :: (List.range p.1).map fun i ↦ p.2.getD i false
private abbrev dlogStep : ((ℕ × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
  let r := q.1.1.1; let j := q.1.2; let st := q.2
  let cur := (List.range r).map fun i ↦ st.getD (i + 1) false
  let abits := (List.range j).map fun i ↦ st.getD (i + 1 + r) false
  let pow := bitsSqPowMod r cur (r - 3 - j)
  let isOne := bitsModEq r pow (toBits r 1)
  let isG := bitsModEq r pow (bitsSqPowMod r (toBits r 5) (r - 3))
  let bit := !isOne && isG
  let cur' := if bit then bitsMulMod r cur (bitsSqPowMod r (bitsInvFive r) j) else cur
  (st.getD 0 false && (isOne || isG)) :: (cur' ++ abits ++ [bit])

/-- Pohlig--Hellman discrete logarithm modulo `2 ^ r` in base `5`, returning `[ok] ++ a_bits`. -/
@[expose] def bitsDLog5 (r : ℕ) (x : List Bool) : List Bool :=
  let final := iterUnary (fun q : ((ℕ × List Bool) × ℕ) × List Bool ↦
      let r' := q.1.1.1; let j := q.1.2; let st := q.2
      let cur := (List.range r').map fun i ↦ st.getD (i + 1) false
      let abits := (List.range j).map fun i ↦ st.getD (i + 1 + r') false
      let pow := bitsSqPowMod r' cur (r' - 3 - j); let isOne := bitsModEq r' pow (toBits r' 1)
      let isG := bitsModEq r' pow (bitsSqPowMod r' (toBits r' 5) (r' - 3))
      let bit := !isOne && isG
      let cur' := if bit then bitsMulMod r' cur (bitsSqPowMod r' (bitsInvFive r') j) else cur
      (st.getD 0 false && (isOne || isG)) :: (cur' ++ abits ++ [bit]))
    (fun p : ℕ × List Bool ↦ true :: (List.range p.1).map fun i ↦ p.2.getD i false)
    (r, x) (r - 2)
  (final.getD 0 false &&
    bitsModEq r ((List.range r).map fun i ↦ final.getD (i + 1) false) (toBits r 1)) ::
    (List.range (r - 2)).map fun i ↦ final.getD (i + 1 + r) false

private lemma map_getD_cur (ok : Bool) (cur abits : List Bool) (r : ℕ) (hc : cur.length = r) :
    (List.range r).map (fun i ↦ (ok :: (cur ++ abits)).getD (i + 1) false) = cur := by
  refine List.ext_getElem (by simp [hc]) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega)]; simp [hi, hc]
private lemma map_getD_abits (ok : Bool) (cur abits : List Bool) (r k : ℕ)
    (hc : cur.length = r) (ha : abits.length = k) :
    (List.range k).map (fun i ↦ (ok :: (cur ++ abits)).getD (i + 1 + r) false) = abits := by
  refine List.ext_getElem (by simp [ha]) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, show i + 1 + r = (i + r) + 1 by omega,
    List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : cur.length ≤ i + r), hc, Nat.add_sub_cancel]
  simp [show i < abits.length by omega]
private lemma dlog_step_mod (r k : ℕ) (x cur abits : List Bool) (bit : Bool)
    (halen : abits.length = k)
    (hmod : (evalBits cur * 5 ^ evalBits abits) % 2 ^ r = evalBits x % 2 ^ r) :
    (evalBits (if bit then bitsMulMod r cur (bitsSqPowMod r (bitsInvFive r) k) else cur) *
      5 ^ evalBits (abits ++ [bit])) % 2 ^ r = evalBits x % 2 ^ r := by
  rw [evalBits_append, halen]; cases bit
  · simp [hmod]
  · simp only [ite_true, evalBits_bitsMulMod, evalBits_bitsSqPowMod]
    have hone : evalBits [true] = 1 := rfl; rw [hone, mul_one, pow_add]
    have h5inv : (evalBits (bitsInvFive r) ^ (2 ^ k) * 5 ^ (2 ^ k)) % 2 ^ r = 1 % 2 ^ r := by
      rw [← mul_pow, mul_comm, Nat.pow_mod, five_mul_evalBits_bitsInvFive, ← Nat.pow_mod, one_pow]
    have hcon : evalBits cur * (evalBits (bitsInvFive r) ^ 2 ^ k % 2 ^ r) % 2 ^ r ≡
        evalBits cur * evalBits (bitsInvFive r) ^ 2 ^ k [MOD 2 ^ r] := by
      change _ % 2 ^ r = _ % 2 ^ r; rw [Nat.mod_mod, Nat.mul_mod_mod]
    have hmul := Nat.ModEq.mul_right (5 ^ evalBits abits * 5 ^ 2 ^ k) hcon
    change _ % 2 ^ r = _ % 2 ^ r at hmul
    rw [hmul, show evalBits cur * evalBits (bitsInvFive r) ^ 2 ^ k *
        (5 ^ evalBits abits * 5 ^ 2 ^ k) =
        (evalBits cur * 5 ^ evalBits abits) *
          (evalBits (bitsInvFive r) ^ 2 ^ k * 5 ^ 2 ^ k) by ring,
      Nat.mul_mod, hmod, h5inv, Nat.mul_mod_mod, mul_one, Nat.mod_mod]
private lemma dlog_iter_shape (r : ℕ) (x : List Bool) (k : ℕ) :
    ∃ (ok : Bool) (cur abits : List Bool),
      iterUnary dlogStep dlogInit (r, x) k = ok :: (cur ++ abits) ∧
      cur.length = r ∧ abits.length = k ∧
      (evalBits cur * 5 ^ evalBits abits) % 2 ^ r = evalBits x % 2 ^ r := by
  induction k with
  | zero =>
    rw [iterUnary_zero]; exact ⟨true, (List.range r).map fun i ↦ x.getD i false, [], by simp,
      by simp, rfl, by rw [← toBits_eq_map_getD]; simp⟩
  | succ k ih =>
    rcases ih with ⟨ok, cur, abits, hst, hclen, halen, hmod⟩
    rw [iterUnary_succ]; dsimp only [dlogStep]
    rw [hst, map_getD_cur ok cur abits r hclen, map_getD_abits ok cur abits r k hclen halen]
    set pow := bitsSqPowMod r cur (r - 3 - k); set isOne := bitsModEq r pow (toBits r 1)
    set isG := bitsModEq r pow (bitsSqPowMod r (toBits r 5) (r - 3))
    refine ⟨ok && (isOne || isG),
      if (!isOne && isG) then bitsMulMod r cur (bitsSqPowMod r (bitsInvFive r) k) else cur,
      abits ++ [!isOne && isG], by simp [List.append_assoc], by split_ifs <;> simp [hclen],
      by simp [halen], dlog_step_mod r k x cur abits (!isOne && isG) halen hmod⟩

/-- `bitsDLog5 r x` always has bit-length `1 + (r - 2)`. -/
@[simp, grind =] theorem length_bitsDLog5 (r : ℕ) (x : List Bool) :
    (bitsDLog5 r x).length = 1 + (r - 2) := by simp [bitsDLog5, Nat.add_comm]

/-- The exponent bits `(bitsDLog5 r x).tail` evaluate strictly below `2 ^ (r - 2)`. -/
theorem evalBits_bitsDLog5_tail_lt (r : ℕ) (x : List Bool) :
    evalBits (bitsDLog5 r x).tail < 2 ^ (r - 2) := by
  have hlt := evalBits_lt_two_pow (bitsDLog5 r x).tail
  have hlen : (bitsDLog5 r x).tail.length = r - 2 := by simp [bitsDLog5]
  rwa [hlen] at hlt

/-- When `(bitsDLog5 r x).headD false = true`, the tail bits give the base-`5` discrete
logarithm of `evalBits x` modulo `2 ^ r`. -/
theorem evalBits_bitsDLog5_tail_spec (r : ℕ) (x : List Bool)
    (hok : (bitsDLog5 r x).headD false = true) :
    evalBits x % 2 ^ r = 5 ^ evalBits (bitsDLog5 r x).tail % 2 ^ r := by
  change ((iterUnary dlogStep dlogInit (r, x) (r - 2)).getD 0 false &&
    bitsModEq r ((List.range r).map fun i ↦
      (iterUnary dlogStep dlogInit (r, x) (r - 2)).getD (i + 1) false) (toBits r 1)) = true at hok
  change _ = 5 ^ evalBits ((List.range (r - 2)).map fun i ↦
    (iterUnary dlogStep dlogInit (r, x) (r - 2)).getD (i + 1 + r) false) % 2 ^ r
  rcases dlog_iter_shape r x (r - 2) with ⟨ok, cur, abits, hst, hclen, halen, hmod⟩
  rw [hst] at hok ⊢; rcases Bool.and_eq_true_iff.mp hok with ⟨_, hcur⟩
  rw [map_getD_cur ok cur abits r hclen, bitsModEq_iff, evalBits_toBits,
    Nat.mod_mod] at hcur
  rw [map_getD_abits ok cur abits r (r - 2) hclen halen, ← hmod, Nat.mul_mod, hcur,
    ← Nat.mul_mod, one_mul]

private lemma five_coprime_two_pow (r : ℕ) : Nat.Coprime (2 ^ r) 5 :=
  Nat.Coprime.pow_left r (by decide)

/-- If `evalBits x ≡ 5 ^ A (mod 2 ^ r)` for some `A`, then `(bitsDLog5 r x).headD false = true`. -/
theorem bitsDLog5_headD_eq_true_of_pow (r : ℕ) (x : List Bool) {A : ℕ}
    (hA : evalBits x % 2 ^ r = 5 ^ A % 2 ^ r) : (bitsDLog5 r x).headD false = true := by
  change ((iterUnary dlogStep dlogInit (r, x) (r - 2)).getD 0 false &&
    bitsModEq r ((List.range r).map fun i ↦
      (iterUnary dlogStep dlogInit (r, x) (r - 2)).getD (i + 1) false) (toBits r 1)) = true
  rcases lt_or_ge r 3 with hr | hr
  · have hr0 : r - 2 = 0 := by omega
    simp only [hr0, iterUnary_zero]
    have hcur1 : evalBits ((List.range r).map fun i ↦ x.getD i false) % 2 ^ r = 1 % 2 ^ r := by
      rw [← toBits_eq_map_getD, evalBits_toBits, Nat.mod_mod, hA]
      rcases r with _ | _ | _ | r <;> [simp only [pow_zero, Nat.mod_one];
        (rw [pow_one, Nat.pow_mod]; norm_num); (rw [show 2 ^ 2 = 4 by rfl, Nat.pow_mod]; norm_num);
        omega]
    have hcur_eq : (List.range r).map (fun i ↦
        (true :: (List.range r).map fun j ↦ x.getD j false).getD (i + 1) false) =
        (List.range r).map fun i ↦ x.getD i false := by
      simpa using map_getD_cur true ((List.range r).map fun i ↦ x.getD i false) [] r (by simp)
    rw [hcur_eq, List.getD_cons_zero, Bool.true_and, bitsModEq_iff,
      evalBits_toBits, hcur1, Nat.mod_mod]
  · have h5ord : 5 ^ (2 ^ (r - 2)) % 2 ^ r = 1 := by
      have h := five_pow_two_pow_mod_one (r - 2); rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)] at h
    have hA_red : 5 ^ A % 2 ^ r = 5 ^ (A % 2 ^ (r - 2)) % 2 ^ r := by
      conv_lhs => rw [← Nat.div_add_mod A (2 ^ (r - 2))]
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (5 ^ (2 ^ (r - 2))), h5ord, one_pow,
        Nat.mod_mul_mod, one_mul, Nat.mod_mod]
    have hstepInv : ∀ k ≤ r - 2, ∃ ok cur abits,
        iterUnary dlogStep dlogInit (r, x) k = ok :: (cur ++ abits) ∧
        cur.length = r ∧ abits.length = k ∧ ok = true ∧
        evalBits abits = A % 2 ^ k ∧
        (evalBits cur * 5 ^ evalBits abits) % 2 ^ r = evalBits x % 2 ^ r := by
      intro k hk; induction k with
      | zero => rw [iterUnary_zero]; exact ⟨true, (List.range r).map fun i ↦ x.getD i false, [],
          by simp, by simp, rfl, rfl, by simp only [evalBits_nil, pow_zero, Nat.mod_one],
          by rw [← toBits_eq_map_getD, evalBits_toBits, evalBits_nil, pow_zero, mul_one,
            Nat.mod_mod]⟩
      | succ k ih =>
        rcases ih (by omega) with ⟨ok, cur, abits, hst, hclen, halen, hokt, haeq, hcurm⟩
        rw [iterUnary_succ]; dsimp only [dlogStep]
        rw [hst, map_getD_cur ok cur abits r hclen, map_getD_abits ok cur abits r k hclen halen]
        have hbit : ∀ z : Bool, evalBits [z] = z.toNat := fun z ↦ by cases z <;> rfl
        have hA2 : A % 2 ^ (k + 1) = A % 2 ^ k + 2 ^ k * (A.testBit k).toNat := by
          simpa [toBits_add_one_right, evalBits_append, hbit] using (evalBits_toBits (k + 1) A).symm
        have hA_split : A = 2 ^ k * (A.testBit k).toNat + 2 ^ (k + 1) * (A / 2 ^ (k + 1)) +
            A % 2 ^ k := by linarith [Nat.div_add_mod A (2 ^ (k + 1))]
        have hcur_pow : evalBits cur ≡ 5 ^ (2 ^ k * (A.testBit k).toNat +
            2 ^ (k + 1) * (A / 2 ^ (k + 1))) [MOD 2 ^ r] := by
          apply Nat.ModEq.cancel_right_of_coprime ((five_coprime_two_pow r).pow_right (A % 2 ^ k))
          change (evalBits cur * 5 ^ (A % 2 ^ k)) % 2 ^ r = _
          rw [← haeq, hcurm, hA, ← pow_add, haeq, ← hA_split]
        have hpow_eq : evalBits (bitsSqPowMod r cur (r - 3 - k)) =
            (5 ^ (2 ^ (r - 3))) ^ (A.testBit k).toNat % 2 ^ r := by
          rw [evalBits_bitsSqPowMod]
          have he1 : 2 ^ k * (A.testBit k).toNat * 2 ^ (r - 3 - k) =
              2 ^ (r - 3) * (A.testBit k).toNat :=
            by rw [mul_right_comm, ← pow_add, show k + (r - 3 - k) = r - 3 by omega]
          have he2 : 2 ^ (k + 1) * (A / 2 ^ (k + 1)) * 2 ^ (r - 3 - k) =
              2 ^ (r - 2) * (A / 2 ^ (k + 1)) :=
            by rw [mul_right_comm, ← pow_add, show k + 1 + (r - 3 - k) = r - 2 by omega]
          have hmod := Nat.ModEq.pow (2 ^ (r - 3 - k)) hcur_pow
          change (evalBits cur) ^ (2 ^ (r - 3 - k)) % 2 ^ r = _ at hmod
          rw [hmod, ← pow_mul, add_mul, he1, he2, pow_add, pow_mul, pow_mul, Nat.mul_mod,
            Nat.pow_mod (5 ^ (2 ^ (r - 2))), h5ord, one_pow, ← Nat.mul_mod, mul_one]
        have hg_ne_one : 5 ^ (2 ^ (r - 3)) % 2 ^ r ≠ 1 % 2 ^ r := by
          have h5g := five_pow_two_pow_mod_eq (r - 3)
          rw [show r - 3 + 3 = r by omega, show r - 3 + 2 = r - 1 by omega] at h5g
          have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
          have hp : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
            rw [← two_mul, mul_comm, ← pow_succ, show r - 1 + 1 = r by omega]
          rw [h5g, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]; omega
        set pow := bitsSqPowMod r cur (r - 3 - k); set isOne := bitsModEq r pow (toBits r 1)
        set isG := bitsModEq r pow (bitsSqPowMod r (toBits r 5) (r - 3))
        have hstep_ok : (isOne || isG) = true ∧ (!isOne && isG) = A.testBit k := by
          have hisOne : isOne = true ↔ evalBits pow % 2 ^ r = 1 % 2 ^ r := by simp [isOne]
          have hisG : isG = true ↔ evalBits pow % 2 ^ r = 5 ^ (2 ^ (r - 3)) % 2 ^ r := by
            simp [isG, Nat.pow_mod]
          cases hb : A.testBit k
          · simp only [hb, Bool.toNat_false, pow_zero] at hpow_eq
            simp [hisOne.mpr (by rw [hpow_eq, Nat.mod_mod])]
          · simp only [hb, Bool.toNat_true, pow_one] at hpow_eq
            have h1f : isOne = false := Bool.eq_false_iff.mpr fun ht ↦
              hg_ne_one ((hisOne.mp ht).symm.trans (by rw [hpow_eq, Nat.mod_mod])).symm
            simp [h1f, hisG.mpr (by rw [hpow_eq, Nat.mod_mod])]
        refine ⟨ok && (isOne || isG),
          if (!isOne && isG) then bitsMulMod r cur (bitsSqPowMod r (bitsInvFive r) k) else cur,
          abits ++ [!isOne && isG], by simp [List.append_assoc], by split_ifs <;> simp [hclen],
          by simp [halen], by simp [hokt, hstep_ok.1],
          by rw [evalBits_append, halen, haeq, hstep_ok.2, hbit, ← hA2],
          dlog_step_mod r k x cur abits (!isOne && isG) halen hcurm⟩
    rcases hstepInv (r - 2) le_rfl with ⟨ok, cur, abits, hst, hclen, _, hokt, haeq, hcurm⟩
    have hcur1 : evalBits cur % 2 ^ r = 1 % 2 ^ r := by
      apply Nat.ModEq.cancel_right_of_coprime ((five_coprime_two_pow r).pow_right (evalBits abits))
      change (evalBits cur * 5 ^ evalBits abits) % 2 ^ r = (1 * 5 ^ evalBits abits) % 2 ^ r
      rw [hcurm, hA, hA_red, haeq, one_mul]
    rw [hst, map_getD_cur ok cur abits r hclen]; simp [hokt, hcur1]

/-- `(bitsDLog5 r x).headD false = true` iff `evalBits x` lies in `⟨5⟩` modulo `2 ^ r`. -/
@[grind =] theorem bitsDLog5_headD_iff (r : ℕ) (x : List Bool) :
    (bitsDLog5 r x).headD false = true ↔
      ∃ a < 2 ^ (r - 2), evalBits x % 2 ^ r = 5 ^ a % 2 ^ r :=
  ⟨fun h ↦ ⟨evalBits (bitsDLog5 r x).tail, evalBits_bitsDLog5_tail_lt r x,
      evalBits_bitsDLog5_tail_spec r x h⟩,
    fun ⟨_, _, ha⟩ ↦ bitsDLog5_headD_eq_true_of_pow r x ha⟩

/-- `bitsDLog5` is computable in polynomial time. -/
theorem computableInPolyTime_bitsDLog5 :
    ComputableInPolyTime (encodeProdList unaryUnit id) (id : List Bool → List Bool)
      (fun p ↦ bitsDLog5 p.1 p.2) := by
  let enc := encodeProdList unaryUnit (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let encF := encodeProdList enc (id : List Bool → List Bool)
  have hr : ComputableInPolyTime encS unaryUnit _ := (pfst.comp pfst).comp pfst
  have hj : ComputableInPolyTime encS unaryUnit _ := pfst.comp psnd
  have hcur := hr.build_bool_list (pgetD (pfst.comp psnd) (padd psnd (pconst 1)))
  have hab := hj.build_bool_list
    (pgetD (pfst.comp psnd) (padd (padd psnd (pconst 1)) (pfst.comp hr)))
  have hpow := (hr.prodMk (hcur.prodMk (psub (psub hr (pconst 3)) hj))).comp
    computableInPolyTime_bitsSqPowMod
  have hone := (hr.prodMk (pconst 1)).comp computableInPolyTime_toBits
  have hg := (hr.prodMk (((hr.prodMk (pconst 5)).comp computableInPolyTime_toBits).prodMk
    (psub hr (pconst 3)))).comp computableInPolyTime_bitsSqPowMod
  have hisOne := (hr.prodMk (hpow.prodMk hone)).comp computableInPolyTime_bitsModEq
  have hisG := (hr.prodMk (hpow.prodMk hg)).comp computableInPolyTime_bitsModEq
  have hbit := hisOne.not.and hisG
  have hinv5p := (hr.prodMk ((hr.comp computableInPolyTime_bitsInvFive).prodMk hj)).comp
    computableInPolyTime_bitsSqPowMod
  have hcur' := ComputableInPolyTime.ite hbit
    ((hr.prodMk (hcur.prodMk hinv5p)).comp computableInPolyTime_bitsMulMod) hcur
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) dlogStep :=
    pcons ((pgetD psnd (pconst 0)).and (hisOne.or hisG))
      (((hcur'.prodMk hab).comp computableInPolyTime_list_append).prodMk
        (hbit.comp computableInPolyTime_list_encodeBool_to_list) |>.comp
          computableInPolyTime_list_append)
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) dlogInit :=
    pcons (pconst true) (pfst.build_bool_list (pgetD (pfst.comp psnd) psnd))
  have hiter := (psub pfst (pconst 2)).iterate_unary hinit hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun ⟨r, x⟩ j hjle ↦ by
      rcases dlog_iter_shape r x j with ⟨_, cur, abits, hst, hclen, halen, _⟩
      rw [hst, List.length_cons, List.length_append, hclen, halen, length_encodeProdList,
        length_unaryUnit]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]; omega
  have hfin := (computableInPolyTime_id enc).prodMk hiter
  have hcurF : ComputableInPolyTime encF (id : List Bool → List Bool) _ :=
    (pfst.comp pfst).build_bool_list (pgetD (pfst.comp psnd) (padd psnd (pconst 1)))
  have habF : ComputableInPolyTime encF (id : List Bool → List Bool) _ :=
    (psub (pfst.comp pfst) (pconst 2)).build_bool_list
      (pgetD (pfst.comp psnd) (padd (padd psnd (pconst 1)) (pfst.comp (pfst.comp pfst))))
  have honeF : ComputableInPolyTime encF (id : List Bool → List Bool) _ :=
    ((pfst.comp pfst).prodMk (pconst 1)).comp computableInPolyTime_toBits
  have hokF : ComputableInPolyTime encF encodeBool _ := (pgetD psnd (pconst 0)).and
    (((pfst.comp pfst).prodMk (hcurF.prodMk honeF)).comp computableInPolyTime_bitsModEq)
  exact (hfin.comp (pcons hokF habF)).of_eq fun ⟨r, x⟩ ↦ rfl

/-! ### Exact Binary Bit-Length `r = 1 + ⌈k log₂ p_n⌉` -/

private abbrev bitLenInit : ℕ × ℕ → List Bool := fun p ↦ toBits (1 + p.2 * (2 * p.1 + 4)) 1
private abbrev bitLenStep : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
  let W' := 1 + q.1.1.2 * (2 * q.1.1.1 + 4)
  bitsMulMod W' q.2 (toBits W' (nthOddPrimeSieve q.1.1.1 q.1.1.1))

/-- Exact binary bit-length `r = 1 + ⌈k log₂ p_n⌉` (computed via `k`-fold `bitsMulMod` of `p_n`
in `W = 1 + k * (2 * n + 4)` bits and `normBits`). -/
@[expose] def sergeevRawBitLen (n k : ℕ) : ℕ :=
  1 + (normBits (iterUnary (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
      let W' := 1 + q.1.1.2 * (2 * q.1.1.1 + 4)
      bitsMulMod W' q.2 (toBits W' (nthOddPrimeSieve q.1.1.1 q.1.1.1)))
    (fun p : ℕ × ℕ ↦ toBits (1 + p.2 * (2 * p.1 + 4)) 1) (n, k) k)).length

private lemma two_mul_add_two_lt_pow (n : ℕ) : 2 * n * (n + 2) < 2 ^ (2 * n + 4) := by
  induction n with | zero => decide | succ n ih =>
    rcases n with _ | n; · decide
    have h1 : 2 * (n + 1 + 1) * (n + 1 + 1 + 2) ≤ 4 * (2 * (n + 1) * (n + 1 + 2)) := by nlinarith
    calc 2 * (n + 1 + 1) * (n + 1 + 1 + 2) < 4 * 2 ^ (2 * (n + 1) + 4) := by omega
      _ = 2 ^ (2 * (n + 1 + 1) + 4) := by
          rw [show 2 * (n + 1 + 1) + 4 = (2 * (n + 1) + 4) + 2 by omega, pow_add]; ring
private lemma sergeevRawBitLen_pow_eq (n k : ℕ) :
    (iterUnary bitLenStep bitLenInit (n, k) k).length = 1 + k * (2 * n + 4) ∧
    evalBits (iterUnary bitLenStep bitLenInit (n, k) k) = nthOddPrimeSieve n n ^ k := by
  set W := 1 + k * (2 * n + 4); set pn := nthOddPrimeSieve n n
  have hpn_lt : pn < 2 ^ (2 * n + 4) := by
    cases n with | zero => dsimp only [pn]; simp | succ n' =>
      dsimp only [pn]; rw [nthOddPrimeSieve_eq (n' + 1) (n' + 1) (by omega) le_rfl]
      exact (nth_prime_le_two_mul_add_two (n' + 1) (by omega)).trans_lt (two_mul_add_two_lt_pow _)
  have hpnk_lt : ∀ j ≤ k, pn ^ j < 2 ^ W := fun j hj ↦ calc
    pn ^ j ≤ (2 ^ (2 * n + 4)) ^ j := Nat.pow_le_pow_left hpn_lt.le j
    _ = 2 ^ (j * (2 * n + 4)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (k * (2 * n + 4)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj)
    _ < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by omega)
  have hinv : ∀ j ≤ k, (iterUnary bitLenStep bitLenInit (n, k) j).length = W ∧
      evalBits (iterUnary bitLenStep bitLenInit (n, k) j) = pn ^ j := fun j hj ↦ by
    induction j with
    | zero =>
      rw [iterUnary_zero]; refine ⟨by simp [W], ?_⟩
      rw [evalBits_toBits, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]; simp
    | succ j ih =>
      rcases ih (by omega) with ⟨_, hval⟩; rw [iterUnary_succ]; dsimp only [bitLenStep]
      refine ⟨by simp [W], ?_⟩
      rw [evalBits_bitsMulMod, hval, evalBits_toBits, Nat.mul_mod_mod, ← pow_succ,
        Nat.mod_eq_of_lt (hpnk_lt (j + 1) hj)]
  exact hinv k le_rfl

/-- Exact formula `sergeevRawBitLen n k = 1 + (Nat.bits (p_n ^ k)).length` for `1 ≤ n`. -/
theorem sergeevRawBitLen_eq (n k : ℕ) (hn : 1 ≤ n) :
    sergeevRawBitLen n k = 1 + (Nat.bits (Nat.nth Nat.Prime n ^ k)).length := by
  change 1 + (normBits (iterUnary bitLenStep bitLenInit (n, k) k)).length = _
  obtain ⟨_, hval⟩ := sergeevRawBitLen_pow_eq n k
  rw [normBits_eq_encodeBinaryNat, encodeBinaryNat_def, hval, nthOddPrimeSieve_eq n n hn le_rfl]

/-- Lower bound `3 ≤ sergeevRawBitLen n k` whenever `1 ≤ n` and `1 ≤ k`. -/
theorem three_le_sergeevRawBitLen (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    3 ≤ sergeevRawBitLen n k := by
  rw [sergeevRawBitLen_eq n k hn]
  have hp3 : 3 ≤ Nat.nth Nat.Prime n := by
    rw [← Nat.nth_prime_one_eq_three]; exact Nat.nth_monotone Nat.infinite_setOfPred_prime hn
  have hpow3 : 3 ≤ Nat.nth Nat.Prime n ^ k := hp3.trans (Nat.le_self_pow (by omega) _)
  suffices h : 2 ≤ (Nat.bits (Nat.nth Nat.Prime n ^ k)).length by omega
  by_contra hlt
  have hof := evalBits_lt_two_pow (encodeBinaryNat (Nat.nth Nat.Prime n ^ k))
  rw [evalBits_encodeBinaryNat, encodeBinaryNat_def] at hof
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (Nat.bits (Nat.nth Nat.Prime n ^ k)).length ≤ 1 by omega)
  omega

/-- Computing `(n, k) ↦ sergeevRawBitLen n k` in unary is polynomial-time computable. -/
theorem computableInPolyTime_sergeevRawBitLen :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ sergeevRawBitLen p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hW0 := padd (pconst 1) ((psnd.prodMk (padd ((pconst 2).prodMk pfst |>.comp
    computableInPolyTime_mul_unary) (pconst 4))).comp computableInPolyTime_mul_unary)
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) bitLenInit :=
    (hW0.prodMk (pconst 1)).comp computableInPolyTime_toBits
  have hW : ComputableInPolyTime encS unaryUnit _ := (pfst.comp pfst).comp hW0
  have hpn : ComputableInPolyTime encS unaryUnit _ :=
    (((pfst.comp pfst).comp pfst).prodMk ((pfst.comp pfst).comp pfst)).comp
      computableInPolyTime_nthOddPrimeSieve
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) bitLenStep :=
    (hW.prodMk (psnd.prodMk ((hW.prodMk hpn).comp computableInPolyTime_toBits))).comp
      computableInPolyTime_bitsMulMod
  let S : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 1
  have hiter := psnd.iterate_unary hinit hstep S fun ⟨n, k⟩ j _ ↦ by
    have hlen : (iterUnary bitLenStep bitLenInit (n, k) j).length = 1 + k * (2 * n + 4) := by
      induction j with | zero => rw [iterUnary_zero]; simp | succ j _ => rw [iterUnary_succ]; simp
    rw [hlen, length_encodeProdList, length_unaryUnit, length_unaryUnit]
    simp [S]; nlinarith
  exact (padd (pconst 1) ((hiter.comp computableInPolyTime_normBits).comp
    (computableInPolyTime_length _))).of_eq fun _ ↦ rfl

/-! ### Raw Sergeev Sequence Terms and List Builder -/

private abbrev sergeevRawTermBits (n k i : ℕ) : List Bool :=
  let r := sergeevRawBitLen n k; let piBits := toBits r (nthOddPrimeSieve n i)
  let dpos := bitsDLog5 r piBits
  if dpos.headD false then normBits dpos.tail
  else normBits (bitsDLog5 r (bitsNegMod r piBits)).tail

/-- The `i`-th raw Sergeev sequence term `h_i` (`0 ≤ h_i < 2^(r-2)`) satisfying
`p_i ≡ ± 5^(h_i) (mod 2^r)`. -/
@[expose] def sergeevRawTerm (n k i : ℕ) : ℕ :=
  let r := sergeevRawBitLen n k; let piBits := toBits r (nthOddPrimeSieve n i)
  let dpos := bitsDLog5 r piBits
  evalBits (if dpos.headD false then normBits dpos.tail
    else normBits (bitsDLog5 r (bitsNegMod r piBits)).tail)

/-- The raw Sergeev sequence `[h_1, ..., h_n]` computed in polynomial time. -/
@[expose] def sergeevRawList (n k : ℕ) : List ℕ :=
  (List.range n).map (fun i ↦ sergeevRawTerm n k (i + 1))

/-- Strict upper bound `sergeevRawTerm n k i < 2 ^ (sergeevRawBitLen n k - 2)`. -/
theorem sergeevRawTerm_lt (n k i : ℕ) : sergeevRawTerm n k i < 2 ^ (sergeevRawBitLen n k - 2) :=
  by dsimp only [sergeevRawTerm]; split_ifs <;> simp [evalBits_bitsDLog5_tail_lt]

private lemma mod_two_mul_cases (z M : ℕ) (hM : 0 < M) :
    z % (2 * M) = z % M ∨ z % (2 * M) = z % M + M := by
  have h1 := (Nat.div_add_mod (z / M) 2).symm; have h2 := (Nat.div_add_mod z M).symm
  have hlt1 := Nat.mod_lt (z / M) (by decide : 0 < 2); have hlt2 := Nat.mod_lt z hM
  have hz : z = (2 * M) * ((z / M) / 2) + (M * ((z / M) % 2) + z % M) := by
    (conv_lhs => rw [h2, h1]); ring
  have hmod : z % (2 * M) = M * ((z / M) % 2) + z % M := by
    conv_lhs => rw [hz, Nat.mul_add_mod, Nat.mod_eq_of_lt (by nlinarith)]
  rcases show (z / M) % 2 = 0 ∨ (z / M) % 2 = 1 by omega with h0 | h1 <;>
    [(left; rw [hmod, h0, mul_zero, zero_add]); (right; rw [hmod, h1, mul_one, add_comm])]
private lemma mod_four_eq_one_pow_five (m y : ℕ) (hy : y % 4 = 1) :
    ∃ a < 2 ^ m, y % 2 ^ (m + 2) = 5 ^ a % 2 ^ (m + 2) := by
  induction m with | zero => exact ⟨0, by decide, by simpa using hy⟩ | succ m ih =>
    rcases ih with ⟨a, ha, haeq⟩
    set M := 2 ^ (m + 2); have hMpos : 0 < M := pow_pos (by decide : 0 < 2) _
    have h2M : 2 ^ (m + 3) = 2 * M := by rw [pow_succ', mul_comm]
    have h5odd : 5 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have h5step : 5 ^ (a + 2 ^ m) % (2 * M) = (5 ^ a + M) % (2 * M) := by
      rw [pow_add, Nat.mul_mod, ← h2M, five_pow_two_pow_mod_eq m, h2M, Nat.mod_mul_mod]
      obtain ⟨q, hq⟩ : ∃ q, 5 ^ a = 2 * q + 1 := ⟨5 ^ a / 2, by omega⟩
      rw [show 5 ^ a * (M + 1) = (2 * M) * q + (5 ^ a + M) by rw [hq]; ring, Nat.mul_add_mod]
    have hltM := Nat.mod_lt y hMpos
    rcases mod_two_mul_cases y M hMpos with hy0 | hy1 <;>
        rcases mod_two_mul_cases (5 ^ a) M hMpos with h50 | h51
    · exact ⟨a, ha.trans (Nat.pow_lt_pow_right (by decide) (by omega)), by rw [h2M, hy0, h50, haeq]⟩
    · refine ⟨a + 2 ^ m, by rw [pow_succ', two_mul]; omega, ?_⟩
      rw [h2M, h5step, Nat.add_mod, h51, ← haeq, Nat.mod_eq_of_lt (by omega : M < 2 * M),
        show y % M + M + M = 2 * M + y % M by omega, Nat.add_mod, Nat.mod_self, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega : y % M < 2 * M), hy0]
    · refine ⟨a + 2 ^ m, by rw [pow_succ', two_mul]; omega, ?_⟩
      rw [h2M, h5step, Nat.add_mod, h50, ← haeq, Nat.mod_eq_of_lt (by omega : M < 2 * M),
        Nat.mod_eq_of_lt (by omega : y % M + M < 2 * M), hy1]
    · exact ⟨a, ha.trans (Nat.pow_lt_pow_right (by decide) (by omega)), by rw [h2M, hy1, h51, haeq]⟩
private lemma odd_pow_five_or_neg (r : ℕ) (hr : 3 ≤ r) (x : ℕ) (hx : x % 2 = 1) :
    ∃ a < 2 ^ (r - 2), x % 2 ^ r = 5 ^ a % 2 ^ r ∨ (x + 5 ^ a) % 2 ^ r = 0 := by
  have hr2 : 2 ≤ r := by omega
  have h4dvd : 4 ∣ 2 ^ r := ⟨2 ^ (r - 2), by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.add_sub_cancel' hr2]⟩
  rcases show x % 4 = 1 ∨ x % 4 = 3 by omega with hx1 | hx3
  · obtain ⟨a, ha, haeq⟩ := mod_four_eq_one_pow_five (r - 2) x hx1
    rw [Nat.sub_add_cancel hr2] at haeq; exact ⟨a, ha, Or.inl haeq⟩
  · have hlt := Nat.mod_lt x (pow_pos (by decide : 0 < 2) r)
    have hmod2 : (x % 2 ^ r) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd x (dvd_pow_self 2 (by omega : r ≠ 0)), hx]
    have hx_pos : 0 < x % 2 ^ r := by omega
    have hy4 : (2 ^ r - x % 2 ^ r) % 4 = 1 := by
      have h4_0 := Nat.mod_eq_zero_of_dvd h4dvd
      have hx4 : (x % 2 ^ r) % 4 = 3 := by rwa [Nat.mod_mod_of_dvd _ h4dvd]
      omega
    obtain ⟨a, ha, haeq⟩ := mod_four_eq_one_pow_five (r - 2) (2 ^ r - x % 2 ^ r) hy4
    rw [Nat.sub_add_cancel hr2] at haeq; refine ⟨a, ha, Or.inr ?_⟩
    rw [Nat.add_mod, ← haeq, Nat.mod_eq_of_lt (by omega : 2 ^ r - x % 2 ^ r < 2 ^ r),
      Nat.add_sub_of_le hlt.le, Nat.mod_self]

/-- Congruence specification `p_i ≡ ± 5 ^ sergeevRawTerm n k i (mod 2 ^ r)` for `1 ≤ i ≤ n`. -/
theorem sergeevRawTerm_spec (n k i : ℕ) (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    let r := sergeevRawBitLen n k; let p := Nat.nth Nat.Prime i
    p % 2 ^ r = 5 ^ sergeevRawTerm n k i % 2 ^ r ∨
      (p + 5 ^ sergeevRawTerm n k i) % 2 ^ r = 0 := by
  dsimp only [sergeevRawTerm]; set r := sergeevRawBitLen n k; set p := Nat.nth Nat.Prime i
  rw [nthOddPrimeSieve_eq n i hi1 hin]
  by_cases hpos : (bitsDLog5 r (toBits r p)).headD false = true
  · rw [ite_eq_left hpos, evalBits_normBits]
    have hspec := evalBits_bitsDLog5_tail_spec r (toBits r p) hpos
    rw [evalBits_toBits, Nat.mod_mod] at hspec; exact Or.inl hspec
  · have hpf : (bitsDLog5 r (toBits r p)).headD false = false := Bool.eq_false_iff.mpr hpos
    rw [ite_eq_right (by rw [hpf]; decide), evalBits_normBits]
    have hp : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hp_odd : p % 2 = 1 := by
      have hp3 : 3 ≤ p := by
        rw [← Nat.nth_prime_one_eq_three]; exact Nat.nth_monotone Nat.infinite_setOfPred_prime hi1
      have := hp.eq_two_or_odd; omega
    have hr2 : 2 ≤ r := by
      change 2 ≤ 1 + (normBits (iterUnary bitLenStep bitLenInit (n, k) k)).length
      obtain ⟨_, hval⟩ := sergeevRawBitLen_pow_eq n k
      rw [normBits_eq_encodeBinaryNat, hval, nthOddPrimeSieve_eq n n hn le_rfl]
      have hpn : Nat.Prime (Nat.nth Nat.Prime n) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
      have hne : encodeBinaryNat (Nat.nth Nat.Prime n ^ k) ≠ [] := fun hz ↦ by
        have := congrArg evalBits hz; simp only [evalBits_encodeBinaryNat, evalBits_nil] at this
        have := pow_pos hpn.pos k; omega
      have := List.length_pos_of_ne_nil hne; omega
    have hp_pos : 0 < p % 2 ^ r := Nat.pos_of_ne_zero fun h0 ↦ by
      have := Nat.mod_mod_of_dvd p (dvd_pow_self 2 (by omega : r ≠ 0)); omega
    have finishNeg : ∀ A, evalBits (bitsNegMod r (toBits r p)) % 2 ^ r = 5 ^ A % 2 ^ r →
        (p + 5 ^ evalBits (bitsDLog5 r (bitsNegMod r (toBits r p))).tail) % 2 ^ r = 0 :=
      fun A hnp ↦ by
        have hspec := evalBits_bitsDLog5_tail_spec r (bitsNegMod r (toBits r p))
          (bitsDLog5_headD_eq_true_of_pow r (bitsNegMod r (toBits r p)) hnp)
        rw [evalBits_bitsNegMod, evalBits_toBits, Nat.mod_mod, Nat.mod_mod] at hspec
        have hlt := Nat.mod_lt p (pow_pos (by decide : 0 < 2) r)
        rw [Nat.mod_eq_of_lt (by omega : 2 ^ r - p % 2 ^ r < 2 ^ r)] at hspec
        rw [Nat.add_mod, ← hspec, Nat.add_sub_of_le hlt.le, Nat.mod_self]
    rcases lt_or_ge r 3 with hr_lt3 | hr_ge3
    · have hr_eq2 : r = 2 := by omega
      refine Or.inr (finishNeg 0 ?_); rw [evalBits_bitsNegMod, evalBits_toBits, Nat.mod_mod, hr_eq2]
      rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with h1 | h3
      · exact absurd (bitsDLog5_headD_eq_true_of_pow r (toBits r p) (A := 0)
          (by rw [evalBits_toBits, hr_eq2, show 2 ^ 2 = 4 by rfl, h1]; rfl)) hpos
      · rw [show 2 ^ 2 = 4 by rfl, h3]; rfl
    · rcases odd_pow_five_or_neg r hr_ge3 p hp_odd with ⟨a, _, ha | ha⟩
      · exact absurd (bitsDLog5_headD_eq_true_of_pow r (toBits r p) (A := a)
          (by rw [evalBits_toBits, Nat.mod_mod]; exact ha)) hpos
      · refine Or.inr (finishNeg a ?_)
        have hlt1 := Nat.mod_lt p (pow_pos (by decide : 0 < 2) r)
        have hlt2 := Nat.mod_lt (5 ^ a) (pow_pos (by decide : 0 < 2) r)
        rw [evalBits_bitsNegMod, evalBits_toBits, Nat.mod_mod, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : 2 ^ r - p % 2 ^ r < 2 ^ r)]
        have h2 : (p % 2 ^ r + 5 ^ a % 2 ^ r) % 2 ^ r = 0 := by rwa [← Nat.add_mod]
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h2
        rcases q with _ | _ | q
        · simp at hq; omega
        · simp at hq; omega
        · have hbig : 2 * 2 ^ r ≤ 2 ^ r * (q + 2) := by nlinarith
          rw [← hq] at hbig; omega

private lemma computableInPolyTime_sergeevRawTermBits :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
      (id : List Bool → List Bool) (fun q ↦ sergeevRawTermBits q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hr : ComputableInPolyTime enc unaryUnit _ := pfst.comp computableInPolyTime_sergeevRawBitLen
  have hpi : ComputableInPolyTime enc unaryUnit _ :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_nthOddPrimeSieve
  have hpiBits := (hr.prodMk hpi).comp computableInPolyTime_toBits
  have hdpos := (hr.prodMk hpiBits).comp computableInPolyTime_bitsDLog5
  have hdneg := (hr.prodMk ((hr.prodMk hpiBits).comp computableInPolyTime_bitsNegMod)).comp
    computableInPolyTime_bitsDLog5
  exact (ComputableInPolyTime.ite (hdpos.comp computableInPolyTime_list_headD)
    ((hdpos.comp computableInPolyTime_list_tail).comp computableInPolyTime_normBits)
    ((hdneg.comp computableInPolyTime_list_tail).comp computableInPolyTime_normBits)).of_eq
      fun _ ↦ rfl
private lemma sergeevRawTermBits_eq_encodeBinaryNat (n k i : ℕ) :
    sergeevRawTermBits n k i = encodeBinaryNat (sergeevRawTerm n k i) := by
  dsimp only [sergeevRawTerm, sergeevRawTermBits]
  split_ifs <;> rw [evalBits_normBits, normBits_eq_encodeBinaryNat]

/-- `sergeevRawList` is computable in polynomial time under `encodeBinaryNatList`. -/
theorem computableInPolyTime_sergeevRawList :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList
      (fun p ↦ sergeevRawList p.1 p.2) :=
  computableInPolyTime_build_binNatList (computableInPolyTime_fst unaryUnit unaryUnit)
    (computableInPolyTime_of_raw
      ((pfst.prodMk (padd psnd (pconst 1))).comp computableInPolyTime_sergeevRawTermBits)
      fun q ↦ sergeevRawTermBits_eq_encodeBinaryNat q.1.1 q.1.2 (q.2 + 1))
end Papers.arxiv_2304_03988
