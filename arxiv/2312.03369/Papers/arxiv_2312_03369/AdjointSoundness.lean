module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bansal, Pramod Subramanyan, Satyadev
   Nandakumar, "Analysis of Linux-PRNG (Pseudo Random Number Generator)", arXiv:2312.03369,
   https://arxiv.org/abs/2312.03369. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03369.AdjointReduction
import Papers.arxiv_2312_03369.AdjointLinearity

/-!
# Soundness of the 448-Variable Adjoint Reduction for 88-Byte Output-Pool Injectivity

Proves the word-history recurrence for 88-byte mixing on the 32-word Linux PRNG output pool
(`outputPoolParams`, `addPtr = 0`, `inputRotate = 0`) and establishes soundness of the three
adjoint propagation stages (`accumMidTree`, `propFront`, `propBack`) defined in
`AdjointReduction`.

## Main results

* `Papers.arxiv_2312_03369.not_formula1Sat_outputPool_88_of_checkTree`: if
  `checkTree mode tree 0 448 = true`, then Formula-1 (`eq:1`, `main.tex:350, 361`) is UNSAT on the
  32-word output pool at length `k = 88`.
-/

public section

namespace Papers.arxiv_2312_03369

private lemma nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private lemma nat_shiftLeft_eq (a s : Nat) : Nat.shiftLeft a s = a <<< s := rfl
private lemma nat_shiftRight_eq (a s : Nat) : Nat.shiftRight a s = a >>> s := rfl

private lemma land_mask32 (x : Nat) : Nat.land x 0xffffffff = x % 2 ^ 32 :=
  Nat.and_two_pow_sub_one_eq_mod x 32

private lemma land_mask8 (x : Nat) : Nat.land x 0xff = x % 2 ^ 8 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

private lemma land_le_right (a b : Nat) : Nat.land a b ≤ b := Nat.and_le_right

private lemma bxor_eq_of_xor_eq {a b c : Bool} (h : (a ^^ b) = c) : a = (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bxor_rev6 (a b c d e f : Bool) :
    (((((a ^^ b) ^^ c) ^^ d) ^^ e) ^^ f) = (((((f ^^ e) ^^ d) ^^ c) ^^ b) ^^ a) := by
  decide +revert

private lemma bxor_rev5 (a b c d e : Bool) :
    ((((a ^^ b) ^^ c) ^^ d) ^^ e) = ((((e ^^ d) ^^ c) ^^ b) ^^ a) := by
  decide +revert

private lemma bxor_rev4 (a b c d : Bool) :
    (((a ^^ b) ^^ c) ^^ d) = (((d ^^ c) ^^ b) ^^ a) := by
  decide +revert

private lemma bxor_front_step (a b c d : Bool) :
    ((a ^^ c) ^^ (d ^^ b)) = ((a ^^ (b ^^ c)) ^^ d) := by
  decide +revert

private lemma bxor_back_step (a b c d : Bool) :
    ((a ^^ b) ^^ (d ^^ c)) = (((c ^^ b) ^^ a) ^^ d) := by
  decide +revert

private lemma bxor_mid_cancel (w a b c d e f : Bool) :
    (w ^^ (((((a ^^ b) ^^ c) ^^ d) ^^ e) ^^ f)) = ((((((w ^^ a) ^^ b) ^^ c) ^^ d) ^^ e) ^^ f) := by
  decide +revert

/-! ### Word-history recurrence for the 32-word output pool (`k = 88`) -/

private def outIdx (k : Nat) (hk : k < 32) : Fin outputPoolParams.poolWords := ⟨k, hk⟩

/-- Step-by-step execution of `mixPoolByte` on the 32-word output pool starting from `zeroPool`,
`addPtr = 0`, `inputRotate = 0`. -/
private def storeStep (mode : RotationMode) (b : Fin 88 → BitVec 8) :
    Nat → EntropyStore outputPoolParams
  | 0 => initStore outputPoolParams (zeroPool outputPoolParams)
  | t + 1 => mixPoolByte mode (storeStep mode b t) (if h : t < 88 then b ⟨t, h⟩ else 0#8)

private lemma storeStep_addPtr_inputRotate (mode : RotationMode) (b : Fin 88 → BitVec 8)
    (t : Nat) :
    (storeStep mode b t).addPtr.val = (32 - t % 32) % 32 ∧
    (storeStep mode b t).inputRotate.val = shiftAt t := by
  induction t with
  | zero => simp [storeStep, initStore_addPtr, initStore_inputRotate, shiftAt_eq]
  | succ t ih =>
    rcases ih with ⟨hp, hr⟩
    simp only [storeStep, mixPoolByte_addPtr, mixPoolByte_inputRotate, prevPtr_val,
      nextRotate_val, outputPoolParams_poolWords, hp, hr, shiftAt_eq]
    have ht : t % 32 < 32 := Nat.mod_lt t (by omega)
    constructor
    · by_cases h0 : t % 32 = 0
      · have h1 : (t + 1) % 32 = 1 := by omega
        simp [h0, h1]
      · by_cases h31 : t % 32 = 31
        · have h1 : (t + 1) % 32 = 0 := by omega
          simp [h31, h1]
        · have h1 : (t + 1) % 32 = t % 32 + 1 := by omega
          have h2 : (32 - t % 32) % 32 = 32 - t % 32 := Nat.mod_eq_of_lt (by omega)
          have h3 : (32 - (t % 32 + 1)) % 32 = 31 - t % 32 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, h2, h3]; omega
    · have hi' : ((32 - t % 32) % 32 + 32 - 1) % 32 = 31 - t % 32 := by omega
      rw [hi']
      by_cases h31 : 31 - t % 32 = 0
      · have hd : (t + 1) / 32 = t / 32 + 1 := by omega
        rw [ite_eq_left h31, hd]; omega
      · have hd : (t + 1) / 32 = t / 32 := by omega
        rw [ite_eq_right h31, hd]; omega

private lemma storeStep_88_eq_mixPool (mode : RotationMode) (b : Fin 88 → BitVec 8) :
    (storeStep mode b 88).pool = mixPool mode (zeroPool outputPoolParams) b := by
  suffices h : ∀ n (hn : n ≤ 88),
      storeStep mode b n =
        mixPoolBytes mode (initStore outputPoolParams (zeroPool outputPoolParams))
          ((List.ofFn b).take n) by
    have h88 := h 88 (Nat.le_refl 88)
    rw [List.take_of_length_le (by simp only [List.length_ofFn, Nat.le_refl])] at h88
    exact congrArg EntropyStore.pool h88
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < 88 := by omega
    have hlen : n < (List.ofFn b).length := by simp only [List.length_ofFn]; exact hlt
    have htake : (List.ofFn b).take (n + 1) = (List.ofFn b).take n ++ [b ⟨n, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp only [List.getElem_ofFn]
    rw [htake, mixPoolBytes_append, ← ih (by omega)]
    simp only [storeStep, hlt, ↓reduceDIte, mixPoolBytes_cons, mixPoolBytes_nil]

/-- The 32-bit word written to `pool[31 - t % 32]` at step `t`. -/
private def histWord (mode : RotationMode) (b : Fin 88 → BitVec 8) (t : Nat) : BitVec 32 :=
  (storeStep mode b (t + 1)).pool (outIdx (31 - t % 32) (by omega))

private lemma storeStep_pool_lag (mode : RotationMode) (b : Fin 88 → BitVec 8) (t : Nat) :
    ∀ lag : Nat, 1 ≤ lag → lag ≤ 32 →
      (storeStep mode b t).pool (outIdx ((31 - t % 32 + lag) % 32) (by omega)) =
        if lag ≤ t then histWord mode b (t - lag) else 0#32 := by
  induction t with
  | zero =>
    intro lag h1 _
    rw [ite_eq_right (by omega : ¬ lag ≤ 0)]
    rfl
  | succ t ih =>
    intro lag h1 h32
    have hp := (storeStep_addPtr_inputRotate mode b t).1
    have hi' : prevPtr outputPoolParams (storeStep mode b t).addPtr =
        outIdx (31 - t % 32) (by omega) := by
      ext; simp only [prevPtr_val, outIdx, outputPoolParams_poolWords, hp]; omega
    have hidx : (31 - (t + 1) % 32 + lag) % 32 = (31 - t % 32 + (lag - 1)) % 32 := by
      have : t % 32 < 32 := Nat.mod_lt t (by omega)
      by_cases h31 : t % 32 = 31
      · have ht1 : (t + 1) % 32 = 0 := by omega
        rw [h31, ht1]; omega
      · have ht1 : (t + 1) % 32 = t % 32 + 1 := by omega
        rw [ht1]; omega
    by_cases hlag1 : lag = 1
    · subst hlag1
      have hfin : outIdx ((31 - (t + 1) % 32 + 1) % 32) (by omega) =
          outIdx (31 - t % 32) (by omega) := by
        ext; simp only [outIdx, hidx]; omega
      rw [hfin, ite_eq_left (by omega : 1 ≤ t + 1), show t + 1 - 1 = t by omega]
      rfl
    · have hne : outIdx ((31 - (t + 1) % 32 + lag) % 32) (by omega) ≠
          prevPtr outputPoolParams (storeStep mode b t).addPtr := by
        rw [hi']
        intro heq
        have hv := congrArg Fin.val heq
        simp only [outIdx, hidx] at hv
        omega
      have hfin : outIdx ((31 - (t + 1) % 32 + lag) % 32) (by omega) =
          outIdx ((31 - t % 32 + (lag - 1)) % 32) (by omega) := by
        ext; exact hidx
      simp only [storeStep, mixPoolByte_pool, ite_eq_right hne]
      rw [hfin, ih (lag - 1) (by omega) (by omega)]
      by_cases hle : lag ≤ t + 1
      · rw [ite_eq_left hle, ite_eq_left (by omega : lag - 1 ≤ t),
          show t - (lag - 1) = t + 1 - lag by omega]
      · rw [ite_eq_right hle, ite_eq_right (by omega : ¬ lag - 1 ≤ t)]

private lemma histWord_zero_of_ge_56 {mode : RotationMode} {b : Fin 88 → BitVec 8}
    (h0 : mixPool mode (zeroPool outputPoolParams) b = zeroPool outputPoolParams)
    {u : Nat} (hu1 : 56 ≤ u) (hu2 : u < 88) :
    histWord mode b u = 0#32 := by
  have hlag := storeStep_pool_lag mode b 88 (88 - u) (by omega) (by omega)
  rw [ite_eq_left (by omega), show 88 - (88 - u) = u by omega] at hlag
  rw [← hlag, storeStep_88_eq_mixPool, h0]
  rfl

private def prevH (x : Nat → BitVec 32) (t lag : Nat) : BitVec 32 :=
  if lag ≤ t then x (t - lag) else 0#32

private lemma histWord_recurrence (mode : RotationMode) (b : Fin 88 → BitVec 8)
    {t : Nat} (ht : t < 88) :
    twistStepInv (histWord mode b t) ^^^
      prevH (histWord mode b) t 32 ^^^
      prevH (histWord mode b) t 26 ^^^
      prevH (histWord mode b) t 19 ^^^
      prevH (histWord mode b) t 14 ^^^
      prevH (histWord mode b) t 7 ^^^
      prevH (histWord mode b) t 1 =
    rotateWord mode (BitVec.setWidth 32 (b ⟨t, ht⟩)) (shiftAt t) := by
  have hp := (storeStep_addPtr_inputRotate mode b t).1
  have hr := (storeStep_addPtr_inputRotate mode b t).2
  have hi' : prevPtr outputPoolParams (storeStep mode b t).addPtr =
      outIdx (31 - t % 32) (by omega) := by
    ext; simp only [prevPtr_val, outIdx, outputPoolParams_poolWords, hp]; omega
  have hstep : histWord mode b t =
      twistStep (rotateWord mode (BitVec.setWidth 32 (b ⟨t, ht⟩)) (shiftAt t) ^^^
        (storeStep mode b t).pool (outIdx (31 - t % 32) (by omega)) ^^^
        tapXor (storeStep mode b t).pool (outIdx (31 - t % 32) (by omega))) := by
    simp only [histWord, storeStep, mixPoolByte_pool, hi', hr, ht, ↓reduceDIte, ↓reduceIte]
  have hinv := congrArg twistStepInv hstep
  rw [twistStepInv_twistStep] at hinv
  have hlag32 : (storeStep mode b t).pool (outIdx (31 - t % 32) (by omega)) =
      prevH (histWord mode b) t 32 := by
    have h := storeStep_pool_lag mode b t 32 (by omega) (by omega)
    have hidx : outIdx ((31 - t % 32 + 32) % 32) (by omega) =
        outIdx (31 - t % 32) (by omega) := by
      ext; simp only [outIdx]; omega
    rwa [hidx] at h
  have hlag_tap : ∀ tap : Nat, 1 ≤ tap → tap ≤ 32 →
      (storeStep mode b t).pool
          (tapIndex outputPoolParams (outIdx (31 - t % 32) (by omega)) tap) =
        prevH (histWord mode b) t tap := by
    intro tap h1 h32
    have h := storeStep_pool_lag mode b t tap h1 h32
    have hti : tapIndex outputPoolParams (outIdx (31 - t % 32) (by omega)) tap =
        outIdx ((31 - t % 32 + tap) % 32) (by omega) := by
      ext; rfl
    rwa [hti]
  have ht1 : outputPoolParams.tap1 = 26 := rfl
  have ht2 : outputPoolParams.tap2 = 19 := rfl
  have ht3 : outputPoolParams.tap3 = 14 := rfl
  have ht4 : outputPoolParams.tap4 = 7 := rfl
  have ht5 : outputPoolParams.tap5 = 1 := rfl
  have htap : tapXor (storeStep mode b t).pool (outIdx (31 - t % 32) (by omega)) =
      prevH (histWord mode b) t 26 ^^^ prevH (histWord mode b) t 19 ^^^
      prevH (histWord mode b) t 14 ^^^ prevH (histWord mode b) t 7 ^^^
      prevH (histWord mode b) t 1 := by
    rw [tapXor_eq, ht1, ht2, ht3, ht4, ht5,
      hlag_tap 26 (by omega) (by omega), hlag_tap 19 (by omega) (by omega),
      hlag_tap 14 (by omega) (by omega), hlag_tap 7 (by omega) (by omega),
      hlag_tap 1 (by omega) (by omega)]
  rw [hlag32, htap] at hinv
  rw [hinv]
  set r := rotateWord mode (BitVec.setWidth 32 (b ⟨t, ht⟩)) (shiftAt t)
  set p32 := prevH (histWord mode b) t 32
  set p26 := prevH (histWord mode b) t 26
  set p19 := prevH (histWord mode b) t 19
  set p14 := prevH (histWord mode b) t 14
  set p7 := prevH (histWord mode b) t 7
  set p1 := prevH (histWord mode b) t 1
  have hcancel :
      (r ^^^ p32 ^^^ (p26 ^^^ p19 ^^^ p14 ^^^ p7 ^^^ p1)) ^^^ p32 ^^^ p26 ^^^ p19 ^^^ p14 ^^^
        p7 ^^^ p1 =
      r ^^^ (p32 ^^^ p32) ^^^ (p26 ^^^ p26) ^^^ (p19 ^^^ p19) ^^^ (p14 ^^^ p14) ^^^ (p7 ^^^ p7) ^^^
        (p1 ^^^ p1) := by ac_rfl
  rw [hcancel]
  simp

/-! ### Soundness of the three adjoint stages (`accumMidTree`, `propFront`, `propBack`) -/

private lemma dotHist_midContrib {mode : RotationMode} {b : Fin 88 → BitVec 8}
    (lo hi : Nat) {idx : Nat} (hidx : idx < 19) :
    dotHist 0 56 (midContrib mode lo hi idx) (histWord mode b) = false := by
  set t := 24 + idx
  set raw := if idx < 10 then getWNat lo idx else getWNat hi (idx - 10)
  set mNat := Nat.land raw (Nat.xor 0xffffffff (rotWindowMask mode (shiftAt t)))
  have hm_lt : mNat < 2 ^ 32 := by
    have h2 : Nat.xor 0xffffffff (rotWindowMask mode (shiftAt t)) < 2 ^ 32 := by
      rw [nat_xor_eq]; exact Nat.xor_lt_two_pow (by omega) (rotWindowMask_lt mode (shiftAt t))
    exact Nat.lt_of_le_of_lt (land_le_right _ _) h2
  have htw_lt : twistInvAdjNat mNat < 2 ^ 32 :=
    twist1InvAdjNat_lt (twist1InvAdjNat_lt (twist1InvAdjNat_lt hm_lt))
  have hm_toNat : (BitVec.ofNat 32 mNat).toNat = mNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
  have hrec := histWord_recurrence mode b (show t < 88 by omega)
  have hdot0 : dotBV (BitVec.ofNat 32 mNat)
      (rotateWord mode (BitVec.setWidth 32 (b ⟨t, by omega⟩)) (shiftAt t)) = false :=
    dotBV_masked_window mode raw (shiftAt t) (b ⟨t, by omega⟩)
  rw [← hrec] at hdot0
  simp only [dotBV_xor_right] at hdot0
  have htw : dotBV (BitVec.ofNat 32 (twistInvAdjNat mNat)) (histWord mode b t) =
      dotBV (BitVec.ofNat 32 mNat) (twistStepInv (histWord mode b t)) := by
    have h := dotBV_twistInvAdj (BitVec.ofNat 32 mNat) (histWord mode b t)
    rwa [hm_toNat] at h
  have hmid_eq := midMask_eq_condWordMask t
  have hmid_nd : ((([(true, t - 1), (true, t - 7), (true, t - 14), (true, t - 19),
      (decide (t ≥ 26), t - 26), (decide (t ≥ 32), t - 32)].filter Prod.fst).map
        Prod.snd).Nodup) := by
    by_cases h26 : t ≥ 26 <;> by_cases h32 : t ≥ 32 <;> simp [h26, h32] <;> omega
  have hmid_dot : dotHist 0 56 (mNat * midMask t) (histWord mode b) =
      (dotBV (BitVec.ofNat 32 mNat) (prevH (histWord mode b) t 32) ^^
       dotBV (BitVec.ofNat 32 mNat) (prevH (histWord mode b) t 26) ^^
       dotBV (BitVec.ofNat 32 mNat) (prevH (histWord mode b) t 19) ^^
       dotBV (BitVec.ofNat 32 mNat) (prevH (histWord mode b) t 14) ^^
       dotBV (BitVec.ofNat 32 mNat) (prevH (histWord mode b) t 7) ^^
       dotBV (BitVec.ofNat 32 mNat) (prevH (histWord mode b) t 1)) := by
    rw [hmid_eq, dotHist_mul_condWordMask hm_lt _ hmid_nd]
    simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, decide_eq_true_eq,
      show (0 : Nat) ≤ t - 1 ∧ t - 1 < 56 by omega,
      show (0 : Nat) ≤ t - 7 ∧ t - 7 < 56 by omega,
      show (0 : Nat) ≤ t - 14 ∧ t - 14 < 56 by omega,
      show (0 : Nat) ≤ t - 19 ∧ t - 19 < 56 by omega,
      show (0 : Nat) ≤ t - 26 ∧ t - 26 < 56 by omega,
      show (0 : Nat) ≤ t - 32 ∧ t - 32 < 56 by omega,
      and_true, ↓reduceIte, prevH,
      show 1 ≤ t by omega, show 7 ≤ t by omega, show 14 ≤ t by omega, show 19 ≤ t by omega]
    by_cases h26 : 26 ≤ t <;> by_cases h32 : 32 ≤ t
    · simp only [h26, h32, ↓reduceIte]; exact bxor_rev6 _ _ _ _ _ _
    · simp only [h26, h32, ↓reduceIte, dotBV_zero_right, Bool.xor_false, Bool.false_xor]
      exact bxor_rev5 _ _ _ _ _
    · omega
    · simp only [h26, h32, ↓reduceIte, dotBV_zero_right, Bool.xor_false, Bool.false_xor]
      exact bxor_rev4 _ _ _ _
  change dotHist 0 56 (Nat.xor (Nat.shiftLeft (twistInvAdjNat mNat) (t * 32)) (mNat * midMask t))
    (histWord mode b) = false
  rw [dotHist_xor, dotHist_shiftLeft_word htw_lt, ite_eq_left (by omega : 0 ≤ t ∧ t < 56),
    htw, hmid_dot, bxor_mid_cancel]
  exact hdot0

private lemma dotHist_accumMidTree (mode : RotationMode) (b : Fin 88 → BitVec 8)
    (lo hi d i lim : Nat) (hlim : lim ≤ 19) :
    dotHist 0 56 (accumMidTree mode lo hi d i lim) (histWord mode b) = false := by
  induction d generalizing i with
  | zero =>
    rw [accumMidTree_zero]
    by_cases h : i < lim
    · rw [ite_eq_left h]; exact dotHist_midContrib lo hi (by omega)
    · rw [ite_eq_right h, dotHist_zero]
  | succ d ih =>
    rw [accumMidTree_succ]
    by_cases h : i < lim
    · rw [ite_eq_left h, dotHist_xor, ih i, ih (i + Nat.shiftLeft 1 d)]; rfl
    · rw [ite_eq_right h, dotHist_zero]

/-- Extract byte `idx` from a packed 448-bit `Nat`. -/
private def getBBV (out idx : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (Nat.land (Nat.shiftRight out (idx * 8)) 0xff)

private def dotVarsFront (k : Nat) (out : Nat) (b : Fin 88 → BitVec 8) : Bool :=
  xorRange (fun t ↦ if h : t < 88 then dotBV (getBBV out t) (b ⟨t, h⟩) else false) k

private def dotVarsBack (u : Nat) (out : Nat) (b : Fin 88 → BitVec 8) : Bool :=
  xorRange (fun j ↦ if h : 56 + j < 88 then dotBV (getBBV out (24 + j)) (b ⟨56 + j, h⟩) else false)
    (u - 24)

private lemma getByteNat_lor_ne {out val pos idx : Nat} (hval : val < 256) (hne : idx ≠ pos) :
    Nat.land (Nat.shiftRight (Nat.lor out (Nat.shiftLeft val (8 * pos))) (idx * 8)) 0xff =
      Nat.land (Nat.shiftRight out (idx * 8)) 0xff := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [land_mask8, land_mask8, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp only [decide_eq_true hi, Bool.true_and, nat_shiftRight_eq, Nat.testBit_shiftRight,
      nat_lor_eq, Nat.testBit_or, nat_shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hge : idx * 8 + i ≥ 8 * pos
    · have h8 : 8 ≤ idx * 8 + i - 8 * pos := by omega
      have h0 : val.testBit (idx * 8 + i - 8 * pos) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show val < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by omega) h8))
      simp [h0]
    · simp [hge]
  · simp [hi]

private lemma getBBV_lor_byte {out val pos idx : Nat} (hval : val < 256)
    (hzero : Nat.land (Nat.shiftRight out (pos * 8)) 0xff = 0) :
    getBBV (Nat.lor out (Nat.shiftLeft val (8 * pos))) idx =
      if idx = pos then BitVec.ofNat 8 val else getBBV out idx := by
  by_cases hidx : idx = pos
  · subst hidx
    rw [ite_eq_left rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getBBV, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      land_mask8, Nat.testBit_mod_two_pow, nat_shiftRight_eq, Nat.testBit_shiftRight,
      nat_lor_eq, Nat.testBit_or, nat_shiftLeft_eq, Nat.testBit_shiftLeft]
    have h0 : out.testBit (idx * 8 + i) = false := by
      have hz := congrArg (fun x ↦ x.testBit i) hzero
      rw [land_mask8, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
        nat_shiftRight_eq, Nat.testBit_shiftRight, Nat.zero_testBit] at hz
      exact hz
    simp [h0, show idx * 8 + i ≥ 8 * idx by omega, show idx * 8 + i - 8 * idx = i by omega]
  · rw [ite_eq_right hidx]
    unfold getBBV
    rw [getByteNat_lor_ne hval hidx]

private lemma propFront_out_bound (mode : RotationMode) (k : Nat) (hk : k ≤ 24) (cx out : Nat) :
    ∀ idx, 24 ≤ idx →
      Nat.land (Nat.shiftRight (propFront mode k cx out) (idx * 8)) 0xff =
        Nat.land (Nat.shiftRight out (idx * 8)) 0xff := by
  induction k generalizing cx out with
  | zero => intro idx _; rfl
  | succ k ih =>
    intro idx hidx
    rw [propFront_succ]
    dsimp only
    set c := twistAdjNat (getWNat cx k)
    set bval := Nat.land (rotAdjNat mode c (shiftAt k)) 0xff
    have hb_lt : bval < 256 := by
      change Nat.land _ 0xff < 256; rw [land_mask8]; exact Nat.mod_lt _ (by omega)
    rw [ih (by omega) _ _ idx hidx, getByteNat_lor_ne hb_lt (by omega)]

private lemma propFront_sound (mode : RotationMode) (b : Fin 88 → BitVec 8)
    (k : Nat) (hk : k ≤ 24) (cx out : Nat)
    (hout : ∀ idx, idx < k → Nat.land (Nat.shiftRight out (idx * 8)) 0xff = 0) :
    dotVarsFront 24 (propFront mode k cx out) b =
      (dotHist 0 k cx (histWord mode b) ^^ dotVarsFront 24 out b) := by
  induction k generalizing cx out with
  | zero => simp [propFront_zero]
  | succ k ih =>
    rw [propFront_succ]
    dsimp only
    set c := twistAdjNat (getWNat cx k)
    set bval := Nat.land (rotAdjNat mode c (shiftAt k)) 0xff
    have hc_lt : c < 2 ^ 32 := twist1AdjNat_lt _
    have hb_lt : bval < 256 := by
      change Nat.land _ 0xff < 256; rw [land_mask8]; exact Nat.mod_lt _ (by omega)
    have hpres : ∀ j, j < k →
        Nat.land (Nat.shiftRight (Nat.lor out (Nat.shiftLeft bval (8 * k))) (j * 8)) 0xff = 0 := by
      intro j hj
      rw [getByteNat_lor_ne hb_lt (by omega)]
      exact hout j (by omega)
    rw [ih (by omega) _ _ hpres]
    have hdv : dotVarsFront 24 (Nat.lor out (Nat.shiftLeft bval (8 * k))) b =
        (dotVarsFront 24 out b ^^ dotBV (BitVec.ofNat 8 bval) (b ⟨k, by omega⟩)) := by
      unfold dotVarsFront
      have hdiff :
          xorRange (fun t ↦ (if h : t < 88 then
              dotBV (getBBV (Nat.lor out (Nat.shiftLeft bval (8 * k))) t) (b ⟨t, h⟩) else false) ^^
            (if h : t < 88 then dotBV (getBBV out t) (b ⟨t, h⟩) else false)) 24 =
          dotBV (BitVec.ofNat 8 bval) (b ⟨k, by omega⟩) := by
        rw [xorRange_single (by omega : k < 24)]
        · have h0 := hout k (by omega)
          have hget := getBBV_lor_byte hb_lt h0 (idx := k)
          rw [ite_eq_left rfl] at hget
          have hget0 : getBBV out k = 0#8 := by unfold getBBV; rw [h0]
          simp only [show k < 88 by omega, ↓reduceDIte, hget, hget0, dotBV_zero_left,
            Bool.xor_false]
        · intro t ht hne
          have hget := getBBV_lor_byte hb_lt (hout k (by omega)) (idx := t)
          rw [ite_eq_right hne] at hget
          simp only [show t < 88 by omega, ↓reduceDIte, hget, Bool.xor_self]
      rw [xorRange_xor] at hdiff
      exact bxor_eq_of_xor_eq hdiff
    have hrec := histWord_recurrence mode b (show k < 88 by omega)
    have hdot_k : dotBV (getWBV cx k) (histWord mode b k) =
        (dotBV (BitVec.ofNat 8 bval) (b ⟨k, by omega⟩) ^^
          dotHist 0 k (c * frontMask k) (histWord mode b)) := by
      have hstep : histWord mode b k =
          twistStep (rotateWord mode (BitVec.setWidth 32 (b ⟨k, by omega⟩)) (shiftAt k) ^^^
            prevH (histWord mode b) k 1 ^^^ prevH (histWord mode b) k 7 ^^^
            prevH (histWord mode b) k 14 ^^^ prevH (histWord mode b) k 19) := by
        have h32 : prevH (histWord mode b) k 32 = 0#32 := by simp [prevH, show ¬ 32 ≤ k by omega]
        have h26 : prevH (histWord mode b) k 26 = 0#32 := by simp [prevH, show ¬ 26 ≤ k by omega]
        rw [h32, h26, BitVec.xor_zero, BitVec.xor_zero] at hrec
        have h2 : twistStepInv (histWord mode b k) =
            rotateWord mode (BitVec.setWidth 32 (b ⟨k, by omega⟩)) (shiftAt k) ^^^
              prevH (histWord mode b) k 1 ^^^ prevH (histWord mode b) k 7 ^^^
              prevH (histWord mode b) k 14 ^^^ prevH (histWord mode b) k 19 := by
          have := congrArg (fun v ↦ v ^^^ prevH (histWord mode b) k 19 ^^^
            prevH (histWord mode b) k 14 ^^^ prevH (histWord mode b) k 7 ^^^
            prevH (histWord mode b) k 1) hrec
          have hsimp :
              (twistStepInv (histWord mode b k) ^^^ prevH (histWord mode b) k 19 ^^^
                prevH (histWord mode b) k 14 ^^^ prevH (histWord mode b) k 7 ^^^
                prevH (histWord mode b) k 1) ^^^
              prevH (histWord mode b) k 19 ^^^ prevH (histWord mode b) k 14 ^^^
              prevH (histWord mode b) k 7 ^^^ prevH (histWord mode b) k 1 =
              twistStepInv (histWord mode b k) ^^^
                (prevH (histWord mode b) k 19 ^^^ prevH (histWord mode b) k 19) ^^^
                (prevH (histWord mode b) k 14 ^^^ prevH (histWord mode b) k 14) ^^^
                (prevH (histWord mode b) k 7 ^^^ prevH (histWord mode b) k 7) ^^^
                (prevH (histWord mode b) k 1 ^^^ prevH (histWord mode b) k 1) := by ac_rfl
          rw [hsimp] at this
          simp only [BitVec.xor_self, BitVec.xor_zero] at this
          rw [this]; ac_rfl
        rw [← twistStep_twistStepInv (histWord mode b k), h2]
      have hget_toNat : (getWBV cx k).toNat = getWNat cx k := toNat_getWBV cx k
      have hc_eq : dotBV (getWBV cx k) (histWord mode b k) =
          dotBV (BitVec.ofNat 32 c)
            (rotateWord mode (BitVec.setWidth 32 (b ⟨k, by omega⟩)) (shiftAt k) ^^^
              prevH (histWord mode b) k 1 ^^^ prevH (histWord mode b) k 7 ^^^
              prevH (histWord mode b) k 14 ^^^ prevH (histWord mode b) k 19) := by
        rw [hstep, ← dotBV_twistAdj, hget_toNat]
      have hc_toNat : (BitVec.ofNat 32 c).toNat = c := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]
      have hb_dot : dotBV (BitVec.ofNat 32 c)
          (rotateWord mode (BitVec.setWidth 32 (b ⟨k, by omega⟩)) (shiftAt k)) =
          dotBV (BitVec.ofNat 8 bval) (b ⟨k, by omega⟩) := by
        rw [← dotBV_rotateWord, ← ofNat_rotAdjNat, hc_toNat, dotBV_setWidth_byte]
        simp [bval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rotAdjNat_lt mode c (shiftAt k))]
      have hf_eq := frontMask_eq_condWordMask k
      have hf_nd : ((([(decide (k ≥ 1), k - 1), (decide (k ≥ 7), k - 7),
          (decide (k ≥ 14), k - 14), (decide (k ≥ 19), k - 19)].filter Prod.fst).map
            Prod.snd).Nodup) := by
        by_cases h1 : k ≥ 1 <;> by_cases h7 : k ≥ 7 <;> by_cases h14 : k ≥ 14 <;>
          by_cases h19 : k ≥ 19 <;> simp [h1, h7, h14, h19] <;> omega
      have hfmask : dotHist 0 k (c * frontMask k) (histWord mode b) =
          (dotBV (BitVec.ofNat 32 c) (prevH (histWord mode b) k 1) ^^
           dotBV (BitVec.ofNat 32 c) (prevH (histWord mode b) k 7) ^^
           dotBV (BitVec.ofNat 32 c) (prevH (histWord mode b) k 14) ^^
           dotBV (BitVec.ofNat 32 c) (prevH (histWord mode b) k 19)) := by
        rw [hf_eq, dotHist_mul_condWordMask hc_lt _ hf_nd]
        simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, decide_eq_true_eq, prevH]
        by_cases h1 : 1 ≤ k <;> by_cases h7 : 7 ≤ k <;> by_cases h14 : 14 ≤ k <;>
          by_cases h19 : 19 ≤ k <;>
          simp only [h1, h7, h14, h19, Nat.zero_le, true_and, false_and, ↓reduceIte,
            show 1 ≤ k → k - 1 < k by omega, show 7 ≤ k → k - 7 < k by omega,
            show 14 ≤ k → k - 14 < k by omega, show 19 ≤ k → k - 19 < k by omega,
            dotBV_zero_right, Bool.xor_false, Bool.false_xor, Bool.xor_assoc]
      rw [hc_eq, dotBV_xor_right, dotBV_xor_right, dotBV_xor_right, dotBV_xor_right,
        hb_dot, hfmask]
      simp only [Bool.xor_assoc]
    rw [hdv, dotHist_xor]
    have hsplit : dotHist 0 (k + 1) cx (histWord mode b) =
        (dotHist 0 k cx (histWord mode b) ^^ dotBV (getWBV cx k) (histWord mode b k)) := by
      rw [dotHist_split 0 k (k + 1) cx (histWord mode b) (by omega) (by omega), dotHist_succ]
    rw [hsplit, hdot_k]
    exact bxor_front_step _ _ _ _

private lemma propBack_sound {mode : RotationMode} {b : Fin 88 → BitVec 8}
    (hzero56 : ∀ u, 56 ≤ u → u < 88 → histWord mode b u = 0#32)
    (rem u : Nat) (hsum : u + rem = 56) (hu : 24 ≤ u) (cx out : Nat)
    (hout : ∀ idx, u ≤ idx → idx < 56 → Nat.land (Nat.shiftRight out (idx * 8)) 0xff = 0) :
    dotVarsBack 56 (propBack mode rem u cx out) b =
      (dotHist u 56 cx (histWord mode b) ^^ dotVarsBack 56 out b) := by
  induction rem generalizing u cx out with
  | zero =>
    have hu56 : u = 56 := by omega
    subst hu56
    simp [propBack_zero]
  | succ rem ih =>
    rw [propBack_succ]
    dsimp only
    set c := getWNat cx u
    set bval := Nat.land (rotAdjNat mode c (shiftAt (u + 32))) 0xff
    have hc_lt : c < 2 ^ 32 := by
      change getWNat cx u < 2 ^ 32
      rw [getWNat_eq, land_mask32]; exact Nat.mod_lt _ (by omega)
    have hb_lt : bval < 256 := by
      change Nat.land _ 0xff < 256; rw [land_mask8]; exact Nat.mod_lt _ (by omega)
    have hpres : ∀ idx, u + 1 ≤ idx → idx < 56 →
        Nat.land (Nat.shiftRight (Nat.lor out (Nat.shiftLeft bval (8 * u))) (idx * 8)) 0xff =
          0 := by
      intro idx hidx1 hidx2
      rw [getByteNat_lor_ne hb_lt (by omega)]
      exact hout idx (by omega) hidx2
    rw [ih (u + 1) (by omega) (by omega) _ _ hpres]
    have hdv : dotVarsBack 56 (Nat.lor out (Nat.shiftLeft bval (8 * u))) b =
        (dotVarsBack 56 out b ^^ dotBV (BitVec.ofNat 8 bval) (b ⟨u + 32, by omega⟩)) := by
      unfold dotVarsBack
      have hdiff :
          xorRange (fun j ↦ (if h : 56 + j < 88 then
              dotBV (getBBV (Nat.lor out (Nat.shiftLeft bval (8 * u))) (24 + j)) (b ⟨56 + j, h⟩)
              else false) ^^
            (if h : 56 + j < 88 then
              dotBV (getBBV out (24 + j)) (b ⟨56 + j, h⟩) else false)) 32 =
          dotBV (BitVec.ofNat 8 bval) (b ⟨u + 32, by omega⟩) := by
        rw [xorRange_single (show u - 24 < 32 by omega)]
        · have h0 := hout u (Nat.le_refl u) (by omega)
          have hget := getBBV_lor_byte hb_lt h0 (idx := u)
          rw [ite_eq_left rfl] at hget
          have hget0 : getBBV out u = 0#8 := by unfold getBBV; rw [h0]
          have heq1 : 24 + (u - 24) = u := by omega
          have heq2 : 56 + (u - 24) = u + 32 := by omega
          simp only [heq1, heq2, show u + 32 < 88 by omega, ↓reduceDIte, hget, hget0,
            dotBV_zero_left, Bool.xor_false]
        · intro j hj hne
          have hget := getBBV_lor_byte hb_lt (hout u (Nat.le_refl u) (by omega)) (idx := 24 + j)
          rw [ite_eq_right (by omega)] at hget
          simp only [show 56 + j < 88 by omega, ↓reduceDIte, hget, Bool.xor_self]
      rw [xorRange_xor] at hdiff
      exact bxor_eq_of_xor_eq hdiff
    have hrec := histWord_recurrence mode b (show u + 32 < 88 by omega)
    rw [hzero56 (u + 32) (by omega) (by omega), twistStepInv_zero, BitVec.zero_xor] at hrec
    have h32eq : prevH (histWord mode b) (u + 32) 32 = histWord mode b u := by
      simp [prevH, show 32 ≤ u + 32 by omega]
    rw [h32eq] at hrec
    have hxu : histWord mode b u =
        rotateWord mode (BitVec.setWidth 32 (b ⟨u + 32, by omega⟩)) (shiftAt (u + 32)) ^^^
        prevH (histWord mode b) (u + 32) 26 ^^^
        prevH (histWord mode b) (u + 32) 19 ^^^
        prevH (histWord mode b) (u + 32) 14 ^^^
        prevH (histWord mode b) (u + 32) 7 ^^^
        prevH (histWord mode b) (u + 32) 1 := by
      have := congrArg (fun v ↦ v ^^^
        prevH (histWord mode b) (u + 32) 26 ^^^ prevH (histWord mode b) (u + 32) 19 ^^^
        prevH (histWord mode b) (u + 32) 14 ^^^ prevH (histWord mode b) (u + 32) 7 ^^^
        prevH (histWord mode b) (u + 32) 1) hrec
      have hsimp :
          (histWord mode b u ^^^ prevH (histWord mode b) (u + 32) 26 ^^^
            prevH (histWord mode b) (u + 32) 19 ^^^ prevH (histWord mode b) (u + 32) 14 ^^^
            prevH (histWord mode b) (u + 32) 7 ^^^ prevH (histWord mode b) (u + 32) 1) ^^^
          prevH (histWord mode b) (u + 32) 26 ^^^ prevH (histWord mode b) (u + 32) 19 ^^^
          prevH (histWord mode b) (u + 32) 14 ^^^ prevH (histWord mode b) (u + 32) 7 ^^^
          prevH (histWord mode b) (u + 32) 1 =
          histWord mode b u ^^^
            (prevH (histWord mode b) (u + 32) 26 ^^^ prevH (histWord mode b) (u + 32) 26) ^^^
            (prevH (histWord mode b) (u + 32) 19 ^^^ prevH (histWord mode b) (u + 32) 19) ^^^
            (prevH (histWord mode b) (u + 32) 14 ^^^ prevH (histWord mode b) (u + 32) 14) ^^^
            (prevH (histWord mode b) (u + 32) 7 ^^^ prevH (histWord mode b) (u + 32) 7) ^^^
            (prevH (histWord mode b) (u + 32) 1 ^^^ prevH (histWord mode b) (u + 32) 1) := by ac_rfl
      rw [hsimp] at this
      simpa using this
    have hc_toNat : (getWBV cx u).toNat = c := toNat_getWBV cx u
    have hb_dot : dotBV (getWBV cx u)
        (rotateWord mode (BitVec.setWidth 32 (b ⟨u + 32, by omega⟩)) (shiftAt (u + 32))) =
        dotBV (BitVec.ofNat 8 bval) (b ⟨u + 32, by omega⟩) := by
      rw [← dotBV_rotateWord, ← ofNat_rotAdjNat, hc_toNat, dotBV_setWidth_byte]
      simp [bval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rotAdjNat_lt mode c (shiftAt (u + 32)))]
    have htap_term : ∀ lag : Nat, lag ∈ ([1, 7, 14, 19, 26] : List Nat) →
        (if u + 32 - lag < 56 ∧ u + 1 ≤ u + 32 - lag ∧ u + 32 - lag < 56 then
          dotBV (BitVec.ofNat 32 c) (histWord mode b (u + 32 - lag)) else false) =
        dotBV (getWBV cx u) (prevH (histWord mode b) (u + 32) lag) := by
      intro lag hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hge1 : u + 1 ≤ u + 32 - lag := by omega
      have hle : lag ≤ u + 32 := by omega
      simp only [prevH, hle, ↓reduceIte]
      by_cases hlt : u + 32 - lag < 56
      · simp [hlt, hge1, getWBV_eq_ofNat, c]
      · simp only [hlt, false_and, ↓reduceIte]
        rw [hzero56 (u + 32 - lag) (by omega) (by omega), dotBV_zero_right]
    have hb_eq := backMask_eq_condWordMask u
    have hb_nd : ((([(decide (u + 32 - 1 < 56), u + 32 - 1),
        (decide (u + 32 - 7 < 56), u + 32 - 7), (decide (u + 32 - 14 < 56), u + 32 - 14),
        (decide (u + 32 - 19 < 56), u + 32 - 19),
        (decide (u + 32 - 26 < 56), u + 32 - 26)].filter Prod.fst).map Prod.snd).Nodup) := by
      have hall : (([(decide (u + 32 - 1 < 56), u + 32 - 1),
          (decide (u + 32 - 7 < 56), u + 32 - 7), (decide (u + 32 - 14 < 56), u + 32 - 14),
          (decide (u + 32 - 19 < 56), u + 32 - 19),
          (decide (u + 32 - 26 < 56), u + 32 - 26)].map Prod.snd)).Nodup := by
        simp
      exact hall.sublist (List.filter_sublist.map Prod.snd)
    have hbmask : dotHist (u + 1) 56 (c * backMask u) (histWord mode b) =
        (dotBV (getWBV cx u) (prevH (histWord mode b) (u + 32) 26) ^^
         dotBV (getWBV cx u) (prevH (histWord mode b) (u + 32) 19) ^^
         dotBV (getWBV cx u) (prevH (histWord mode b) (u + 32) 14) ^^
         dotBV (getWBV cx u) (prevH (histWord mode b) (u + 32) 7) ^^
         dotBV (getWBV cx u) (prevH (histWord mode b) (u + 32) 1)) := by
      rw [hb_eq, dotHist_mul_condWordMask hc_lt _ hb_nd]
      simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, decide_eq_true_eq]
      rw [htap_term 1 (by simp), htap_term 7 (by simp), htap_term 14 (by simp),
        htap_term 19 (by simp), htap_term 26 (by simp)]
      exact bxor_rev5 _ _ _ _ _
    have hdot_u : dotBV (getWBV cx u) (histWord mode b u) =
        (dotBV (BitVec.ofNat 8 bval) (b ⟨u + 32, by omega⟩) ^^
          dotHist (u + 1) 56 (c * backMask u) (histWord mode b)) := by
      rw [hxu, dotBV_xor_right, dotBV_xor_right, dotBV_xor_right, dotBV_xor_right,
        dotBV_xor_right, hb_dot, hbmask]
      simp only [Bool.xor_assoc]
    rw [hdv, dotHist_xor]
    have hsplit : dotHist u 56 cx (histWord mode b) =
        (dotBV (getWBV cx u) (histWord mode b u) ^^ dotHist (u + 1) 56 cx (histWord mode b)) := by
      rw [dotHist_split u (u + 1) 56 cx (histWord mode b) (by omega) (by omega), dotHist_succ]
    rw [hsplit, hdot_u]
    exact bxor_back_step _ _ _ _

private lemma propBack_preserves_front (mode : RotationMode) (rem u cx out : Nat) (hu : 24 ≤ u) :
    ∀ idx, idx < 24 →
      Nat.land (Nat.shiftRight (propBack mode rem u cx out) (idx * 8)) 0xff =
        Nat.land (Nat.shiftRight out (idx * 8)) 0xff := by
  induction rem generalizing u cx out with
  | zero => intro idx _; rfl
  | succ rem ih =>
    intro idx hidx
    rw [propBack_succ]
    dsimp only
    set bval := Nat.land (rotAdjNat mode (getWNat cx u) (shiftAt (u + 32))) 0xff
    have hb_lt : bval < 256 := by
      change Nat.land _ 0xff < 256; rw [land_mask8]; exact Nat.mod_lt _ (by omega)
    rw [ih (u + 1) _ _ (by omega) idx hidx, getByteNat_lor_ne hb_lt (by omega)]

private lemma dotVars_evalCert_eq_false {mode : RotationMode} {b : Fin 88 → BitVec 8}
    (h0 : mixPool mode (zeroPool outputPoolParams) b = zeroPool outputPoolParams)
    (lo hi : Nat) :
    (dotVarsFront 24 (evalCert mode lo hi) b ^^
      dotVarsBack 56 (evalCert mode lo hi) b) = false := by
  have hzero56 : ∀ u, 56 ≤ u → u < 88 → histWord mode b u = 0#32 :=
    fun u h1 h2 ↦ histWord_zero_of_ge_56 h0 h1 h2
  set cx := accumMidTree mode lo hi 5 0 19
  set out1 := propFront mode 24 cx 0
  have hfront_eq : dotVarsFront 24 (evalCert mode lo hi) b = dotVarsFront 24 out1 b := by
    unfold dotVarsFront
    refine xorRange_congr fun t ht ↦ ?_
    simp only [show t < 88 by omega, ↓reduceDIte]
    change dotBV (getBBV (propBack mode 32 24 cx out1) t) (b ⟨t, _⟩) = _
    unfold getBBV
    rw [propBack_preserves_front mode 32 24 cx out1 (Nat.le_refl 24) t ht]
  have hfront : dotVarsFront 24 out1 b = dotHist 0 24 cx (histWord mode b) := by
    have h := propFront_sound mode b 24 (Nat.le_refl 24) cx 0 (fun _ _ ↦ by simp)
    have h0' : dotVarsFront 24 0 b = false := by
      unfold dotVarsFront
      rw [xorRange_congr (g := fun _ ↦ false), xorRange_false]
      intro t ht
      have hg : getBBV 0 t = 0#8 := by unfold getBBV; simp
      simp only [show t < 88 by omega, ↓reduceDIte, hg, dotBV_zero_left]
    rw [h0', Bool.xor_false] at h
    exact h
  have hout1_back : ∀ idx, 24 ≤ idx → idx < 56 →
      Nat.land (Nat.shiftRight out1 (idx * 8)) 0xff = 0 := by
    intro idx h1 _
    rw [propFront_out_bound mode 24 (Nat.le_refl 24) cx 0 idx h1]
    simp
  have hback : dotVarsBack 56 (evalCert mode lo hi) b = dotHist 24 56 cx (histWord mode b) := by
    have h := propBack_sound hzero56 32 24 (by omega) (Nat.le_refl 24) cx out1 hout1_back
    have h0' : dotVarsBack 56 out1 b = false := by
      unfold dotVarsBack
      rw [xorRange_congr (g := fun _ ↦ false), xorRange_false]
      intro j hj
      have hg : getBBV out1 (24 + j) = 0#8 := by
        unfold getBBV; rw [hout1_back (24 + j) (by omega) (by omega)]
      simp only [show 56 + j < 88 by omega, ↓reduceDIte, hg, dotBV_zero_left]
    rw [h0', Bool.xor_false] at h
    exact h
  rw [hfront_eq, hfront, hback, ← dotHist_split 0 24 56 cx (histWord mode b) (by omega) (by omega)]
  exact dotHist_accumMidTree mode b lo hi 5 0 19 (Nat.le_refl 19)

private lemma dotVars_shiftLeft_one {j : Nat} (hj : j < 448) (b : Fin 88 → BitVec 8) :
    (dotVarsFront 24 (Nat.shiftLeft 1 j) b ^^ dotVarsBack 56 (Nat.shiftLeft 1 j) b) =
      if h : j < 192 then (b ⟨j / 8, by omega⟩).getLsbD (j % 8)
      else (b ⟨56 + (j - 192) / 8, by omega⟩).getLsbD (j % 8) := by
  have hget : ∀ idx : Nat, getBBV (Nat.shiftLeft 1 j) idx =
      if idx = j / 8 then BitVec.ofNat 8 (Nat.shiftLeft 1 (j % 8)) else 0#8 := by
    intro idx
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : (Nat.shiftLeft 1 j) = 2 ^ j := by rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : (Nat.shiftLeft 1 (j % 8)) = 2 ^ (j % 8) := by
      rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
    simp only [getBBV, h1, h2, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      land_mask8, Nat.testBit_mod_two_pow, nat_shiftRight_eq, Nat.testBit_shiftRight,
      Nat.testBit_two_pow]
    by_cases heq : idx = j / 8
    · subst heq
      rw [ite_eq_left rfl]
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
      by_cases hm : j % 8 = i
      · rw [decide_eq_true (show j = j / 8 * 8 + i by omega), decide_eq_true hm]
      · rw [decide_eq_false (show j ≠ j / 8 * 8 + i by omega), decide_eq_false hm]
    · rw [ite_eq_right heq, BitVec.getLsbD_zero,
        decide_eq_false (show j ≠ idx * 8 + i by omega)]
  have hdot_unit : ∀ (byte : BitVec 8),
      dotBV (BitVec.ofNat 8 (Nat.shiftLeft 1 (j % 8))) byte = byte.getLsbD (j % 8) :=
    fun byte ↦ dotBV_unit_byte (Nat.mod_lt j (by omega : 0 < 8)) byte
  by_cases h192 : j < 192
  · rw [dite_eq_left h192]
    have hfront : dotVarsFront 24 (Nat.shiftLeft 1 j) b =
        (b ⟨j / 8, by omega⟩).getLsbD (j % 8) := by
      unfold dotVarsFront
      rw [xorRange_single (show j / 8 < 24 by omega)]
      · simp only [show j / 8 < 88 by omega, ↓reduceDIte, hget (j / 8), ↓reduceIte, hdot_unit]
      · intro t ht hne
        simp only [show t < 88 by omega, ↓reduceDIte, hget t, ite_eq_right hne, dotBV_zero_left]
    have hback : dotVarsBack 56 (Nat.shiftLeft 1 j) b = false := by
      unfold dotVarsBack
      rw [xorRange_congr (g := fun _ ↦ false), xorRange_false]
      intro t ht
      simp only [show 56 + t < 88 by omega, ↓reduceDIte, hget (24 + t),
        ite_eq_right (show 24 + t ≠ j / 8 by omega), dotBV_zero_left]
    rw [hfront, hback, Bool.xor_false]
  · rw [dite_eq_right h192]
    have hfront : dotVarsFront 24 (Nat.shiftLeft 1 j) b = false := by
      unfold dotVarsFront
      rw [xorRange_congr (g := fun _ ↦ false), xorRange_false]
      intro t ht
      simp only [show t < 88 by omega, ↓reduceDIte, hget t,
        ite_eq_right (show t ≠ j / 8 by omega), dotBV_zero_left]
    have hback : dotVarsBack 56 (Nat.shiftLeft 1 j) b =
        (b ⟨56 + (j - 192) / 8, by omega⟩).getLsbD (j % 8) := by
      unfold dotVarsBack
      rw [xorRange_single (show (j - 192) / 8 < 32 by omega)]
      · have heq : 24 + (j - 192) / 8 = j / 8 := by omega
        simp only [show 56 + (j - 192) / 8 < 88 by omega, ↓reduceDIte, heq, hget (j / 8),
          ↓reduceIte, hdot_unit]
      · intro t ht hne
        simp only [show 56 + t < 88 by omega, ↓reduceDIte, hget (24 + t),
          ite_eq_right (show 24 + t ≠ j / 8 by omega), dotBV_zero_left]
    rw [hfront, hback, Bool.false_xor]

/-! ### Master injectivity theorem for `k = 88` (`eq:1`, `main.tex:350, 361`) -/

/-- **Adjoint Soundness Master Theorem (`eq:1`, `main.tex:350, 361`)**:
if a certificate tree `tree` passes `checkTree mode tree 0 448 = true`, then Formula-1 is
unsatisfiable on the 32-word Linux PRNG output pool (`outputPoolParams`, initial `addPtr = 0`,
`inputRotate = 0`) for `88` input entropy bytes. -/
theorem not_formula1Sat_outputPool_88_of_checkTree (mode : RotationMode) (tree : CertTree)
    (hcheck : checkTree mode tree 0 448 = true) :
    ¬ Formula1Sat outputPoolParams mode ⟨0, by decide⟩ ⟨0, by decide⟩ 88 := by
  rw [formula1Sat_iff]
  rintro ⟨x, i₁, i₂, hne, heq⟩
  rw [mixPoolBytesVec_decompose mode ⟨0, by decide⟩ ⟨0, by decide⟩ x i₁,
    mixPoolBytesVec_decompose mode ⟨0, by decide⟩ ⟨0, by decide⟩ x i₂] at heq
  have hm := xorPool_left_cancel heq
  let b : Fin 88 → BitVec 8 := fun j ↦ i₁ j ^^^ i₂ j
  have hzero : mixPool mode (zeroPool outputPoolParams) b = zeroPool outputPoolParams := by
    change mixPoolBytesVec mode ⟨0, by decide⟩ ⟨0, by decide⟩ (zeroPool outputPoolParams) b = _
    rw [mixPoolBytesVec_zero_xor, hm, xorPool_self]
  have hfront0 : ∀ t (ht : t < 24), b ⟨t, by omega⟩ = 0#8 := by
    intro t ht
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    obtain ⟨lo, hi, hcert⟩ := exists_cert_of_checkTree hcheck (by omega : 0 ≤ 8 * t + k)
      (by omega : 8 * t + k < 448)
    have hdot := dotVars_evalCert_eq_false hzero lo hi
    rw [hcert, dotVars_shiftLeft_one (by omega : 8 * t + k < 448) b,
      dite_eq_left (by omega : 8 * t + k < 192)] at hdot
    simpa [show (8 * t + k) / 8 = t by omega, show (8 * t + k) % 8 = k by omega] using hdot
  have hback0 : ∀ t (ht1 : 56 ≤ t) (ht2 : t < 88), b ⟨t, ht2⟩ = 0#8 := by
    intro t ht1 ht2
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    let j := 192 + 8 * (t - 56) + k
    obtain ⟨lo, hi, hcert⟩ := exists_cert_of_checkTree hcheck (by omega : 0 ≤ j)
      (by omega : j < 448)
    have hdot := dotVars_evalCert_eq_false hzero lo hi
    rw [hcert, dotVars_shiftLeft_one (by omega : j < 448) b,
      dite_eq_right (by omega : ¬ j < 192)] at hdot
    simpa [show 56 + (j - 192) / 8 = t by omega, show j % 8 = k by omega] using hdot
  have hhist_front : ∀ t, t < 24 → histWord mode b t = 0#32 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      have hrec := histWord_recurrence mode b (show t < 88 by omega)
      rw [hfront0 t ht] at hrec
      have hprev : ∀ lag, 1 ≤ lag → prevH (histWord mode b) t lag = 0#32 := by
        intro lag hlag
        unfold prevH
        by_cases hle : lag ≤ t
        · rw [ite_eq_left hle]; exact ih (t - lag) (by omega) (by omega)
        · rw [ite_eq_right hle]
      rw [hprev 32 (by omega), hprev 26 (by omega), hprev 19 (by omega), hprev 14 (by omega),
        hprev 7 (by omega), hprev 1 (by omega)] at hrec
      have h0' : BitVec.setWidth 32 0#8 = 0#32 := by decide
      simp only [BitVec.xor_zero, h0', rotateWord_zero] at hrec
      have := congrArg twistStep hrec
      simpa using this
  have hhist_ge56 : ∀ u, 56 ≤ u → u < 88 → histWord mode b u = 0#32 :=
    fun u h1 h2 ↦ histWord_zero_of_ge_56 hzero h1 h2
  have hhist_back : ∀ d, d ≤ 32 → histWord mode b (56 - d) = 0#32 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      by_cases hd0 : d = 0
      · subst hd0; exact hhist_ge56 56 (by omega) (by omega)
      · set u := 56 - d
        have hrec := histWord_recurrence mode b (show u + 32 < 88 by omega)
        rw [hhist_ge56 (u + 32) (by omega) (by omega), twistStepInv_zero, BitVec.zero_xor,
          hback0 (u + 32) (by omega) (by omega)] at hrec
        have h32 : prevH (histWord mode b) (u + 32) 32 = histWord mode b u := by
          simp [prevH, show 32 ≤ u + 32 by omega]
        have hprev : ∀ lag, 1 ≤ lag → lag ≤ 26 →
            prevH (histWord mode b) (u + 32) lag = 0#32 := by
          intro lag h1 h26
          simp only [prevH, show lag ≤ u + 32 by omega, ↓reduceIte]
          by_cases h56 : 56 ≤ u + 32 - lag
          · exact hhist_ge56 (u + 32 - lag) h56 (by omega)
          · have hsub := ih (56 - (u + 32 - lag)) (by omega) (by omega)
            rwa [show 56 - (56 - (u + 32 - lag)) = u + 32 - lag by omega] at hsub
        rw [h32, hprev 26 (by omega) (by omega), hprev 19 (by omega) (by omega),
          hprev 14 (by omega) (by omega), hprev 7 (by omega) (by omega),
          hprev 1 (by omega) (by omega)] at hrec
        have h0' : BitVec.setWidth 32 0#8 = 0#32 := by decide
        simpa [h0'] using hrec
  have hhist_all : ∀ t, t < 88 → histWord mode b t = 0#32 := by
    intro t ht
    by_cases h24 : t < 24
    · exact hhist_front t h24
    · by_cases h56 : t < 56
      · have h := hhist_back (56 - t) (by omega)
        rwa [show 56 - (56 - t) = t by omega] at h
      · exact hhist_ge56 t (by omega) ht
  apply hne
  funext j
  have hrec := histWord_recurrence mode b j.isLt
  have hprev0 : ∀ lag, prevH (histWord mode b) j.val lag = 0#32 := by
    intro lag
    unfold prevH
    by_cases hle : lag ≤ j.val
    · rw [ite_eq_left hle]; exact hhist_all (j.val - lag) (by omega)
    · rw [ite_eq_right hle]
  rw [hhist_all j.val j.isLt, twistStepInv_zero, hprev0, hprev0, hprev0, hprev0, hprev0, hprev0]
    at hrec
  simp only [BitVec.xor_zero] at hrec
  have hbj : b j = 0#8 := by
    have h1 := rotateWord_injective mode (shiftAt j.val)
      (hrec.symm.trans (rotateWord_zero mode (shiftAt j.val)).symm)
    exact setWidth_byte_injective (h1.trans (by decide : BitVec.setWidth 32 0#8 = 0#32).symm)
  have hxor : i₁ j ^^^ i₂ j = 0#8 := hbj
  have h2 : i₁ j = i₁ j ^^^ (i₂ j ^^^ i₂ j) := by simp
  rw [h2, ← BitVec.xor_assoc, hxor, BitVec.zero_xor]

end Papers.arxiv_2312_03369
