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

import Papers.arxiv_2312_03369.AdjointLinearity
import Papers.arxiv_2312_03369.AdjointSoundness
import Papers.arxiv_2312_03369.CertRolLow
import Papers.arxiv_2312_03369.CertRolHigh
import Papers.arxiv_2312_03369.CertRorLow
import Papers.arxiv_2312_03369.CertRorHigh
public import Papers.arxiv_2312_03369.SymbolicMixer
public import Papers.arxiv_2312_03369.EntropyAndChains

/-!
# Evaluation Results for Linux-PRNG Formula-1 and Formula-2 (`arXiv:2312.03369`, §4.2 & §5)

Combines the kernel-verified dual certificates (`CertRolLow`, `CertRolHigh`, `CertRorLow`,
`CertRorHigh`), the adjoint soundness reduction (`AdjointSoundness`), the Tseitin CNF encoding
(`SymbolicMixer`), and the entropy and combinatorial theorems (`EntropyAndChains`) to establish
all headline claims of:

* Ayush Bansal, Pramod Subramanyan, Satyadev Nandakumar,
  *Analysis of Linux-PRNG (Pseudo Random Number Generator)*, `arXiv:2312.03369`
  (`main.tex`, §§4.2–5, lines 350–376).

## Main results

* **Formula-1 UNSAT up to 88 bytes (`eq:1`, `main.tex:350, 361`)**:
  `formula1_unsat_outputPool_le_88` and `formula1CNF_unsat_outputPool_le_88` prove that Formula-1
  (and its Tseitin CNF `formula1CNF`) is unsatisfiable on the 32-word Linux PRNG output pool for
  every byte count `k ≤ 88` under BOTH Linux kernel left rotation (`RotationMode.left`, `rol32`)
  and the literal right-rotation display formula at `main.tex:276` (`RotationMode.right`, `ror32`).
* **Formula-1 sharpness at `k = 128` (`rol32`) and `k ≥ 129` (both modes)**:
  `formula1_sat_outputPool_128_rol32` exhibits a kernel-verified nonzero 128-byte kernel witness
  showing Formula-1 is SAT for all `k ≥ 128` under `rol32` (strictly sharper than the 129-byte
  pigeonhole threshold `formula1_sat_outputPool_ge_129`).
* **Formula-2 SAT for `1 ≤ k ≤ 288` and all `k ≥ 1` (`eq:2`, `main.tex:352, 362`)**:
  `formula2_sat_outputPool_1_to_288`, `formula2CNF_sat_outputPool_1_to_288`,
  `formula2_sat_outputPool_of_pos`, and `formula2_sat_inputPool_of_pos`.
* **Combined entropy preservation (`main.tex:155–167, 250, 361`)**:
  `entropy_preservation_outputPool_le_88` proves that mixing `k ≤ 88` independent entropy bytes into
  the output pool preserves both the pool's Shannon/min-entropy and the full Shannon entropy of the
  input source.
-/

public section

namespace Papers.arxiv_2312_03369

/-! ### Formula-1 UNSAT on the 32-word output pool for all `k ≤ 88` (`eq:1`, `main.tex:361`) -/

/-- **Formula-1 UNSAT at `k = 88` under Linux kernel `rol32` (`eq:1`, `main.tex:350, 361`)**. -/
theorem formula1_unsat_outputPool_88_rol32 :
    ¬ Formula1Sat outputPoolParams .left ⟨0, by decide⟩ ⟨0, by decide⟩ 88 := by
  refine not_formula1Sat_outputPool_88_of_checkTree .left
    (CertTree.node certRolLow certRolHigh) ?_
  rw [checkTree_node, show (0 + 448) / 2 = 224 by decide,
    checkTree_certRolLow, checkTree_certRolHigh, Bool.and_self]

/-- **Formula-1 UNSAT at `k = 88` under literal `main.tex:276` `ror32` (`eq:1`, `main.tex:361`)**.
-/
theorem formula1_unsat_outputPool_88_ror32 :
    ¬ Formula1Sat outputPoolParams .right ⟨0, by decide⟩ ⟨0, by decide⟩ 88 := by
  refine not_formula1Sat_outputPool_88_of_checkTree .right
    (CertTree.node certRorLow certRorHigh) ?_
  rw [checkTree_node, show (0 + 448) / 2 = 224 by decide,
    checkTree_certRorLow, checkTree_certRorHigh, Bool.and_self]

/-- **Formula-1 UNSAT for every `k ≤ 88` under BOTH rotation modes (`eq:1`, `main.tex:350, 361`)**:
no two distinct `k`-byte entropy inputs (`k ≤ 88`) can drive the 32-word Linux PRNG output pool
from a common initial pool state to the same final state. -/
theorem formula1_unsat_outputPool_le_88 (mode : RotationMode) {k : Nat} (hk : k ≤ 88) :
    ¬ Formula1Sat outputPoolParams mode ⟨0, by decide⟩ ⟨0, by decide⟩ k := by
  cases mode
  · exact not_formula1Sat_of_le hk formula1_unsat_outputPool_88_rol32
  · exact not_formula1Sat_of_le hk formula1_unsat_outputPool_88_ror32

/-- **Formula-1 Tseitin CNF UNSAT for every `k ≤ 88` (`eq:1`, `main.tex:350, 361`)**:
the Tseitin CNF `formula1CNF` constructed by `Entropy-Mixer` is unsatisfiable for every `k ≤ 88`
under both rotation modes. -/
theorem formula1CNF_unsat_outputPool_le_88 (mode : RotationMode) {k : Nat} (hk : k ≤ 88) :
    ¬ (formula1CNF outputPoolParams mode ⟨0, by decide⟩ ⟨0, by decide⟩ k).Satisfiable := by
  rw [satisfiable_formula1CNF_iff]
  exact formula1_unsat_outputPool_le_88 mode hk

/-- **Formula-1 UNSAT on the 4096-bit input pool for every `k ≤ 128` (`eq:1`)**:
holds for both rotation modes and every initial `(ptr, rot)`. -/
theorem formula1_unsat_inputPool_le_128 (mode : RotationMode)
    (ptr : Fin inputPoolParams.poolWords) (rot : Fin 32) {k : Nat} (hk : k ≤ 128) :
    ¬ Formula1Sat inputPoolParams mode ptr rot k :=
  not_formula1Sat_of_le_poolWords inputPoolParams mode ptr rot hk

/-- **Formula-1 Tseitin CNF UNSAT on the 4096-bit input pool for every `k ≤ 128`**. -/
theorem formula1CNF_unsat_inputPool_le_128 (mode : RotationMode)
    (ptr : Fin inputPoolParams.poolWords) (rot : Fin 32) {k : Nat} (hk : k ≤ 128) :
    ¬ (formula1CNF inputPoolParams mode ptr rot k).Satisfiable := by
  rw [satisfiable_formula1CNF_iff]
  exact formula1_unsat_inputPool_le_128 mode ptr rot hk

/-! ### Formula-1 sharpness: explicit 128-byte collision (`rol32`) and `k ≥ 129` pigeonhole -/

private lemma nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_shiftRight_eq (a s : Nat) : Nat.shiftRight a s = a >>> s := rfl

private lemma land_mask32 (x : Nat) : Nat.land x 0xffffffff = x % 2 ^ 32 :=
  Nat.and_two_pow_sub_one_eq_mod x 32

private lemma land_mask8 (x : Nat) : Nat.land x 0xff = x % 2 ^ 8 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

/-- Packed 1024-bit `Nat` holding a nonzero 128-byte kernel witness for Linux kernel `rol32` on
the 32-word output pool (`rank(M_128) = 1022 < 1024`). -/
private def kernelWitness128Nat : Nat :=
  0x4a55d95b5e6491c68bd97a48d39e5141e1ec6808a70732a98c1f08bf7072865a +
  Nat.shiftLeft 0x4f73fff948f09196c1cd742e5973efe6f076f20191cdcaa543194268169789ba 256 +
  Nat.shiftLeft 0x478d0f1c177f3e592d8fef91d4540c9646ba4cac738b95f4ed7927c74e3ef2cc 512 +
  Nat.shiftLeft 0x20a1182ea545f2ee376c6762081c2fdfaf6cbfdd3a3d5dd3c4aa7a3ff6aa76e6 768

/-- Explicit 128-byte nonzero input vector colliding with the all-zero 128-byte input on the
32-word Linux PRNG output pool under `rol32` (`RotationMode.left`). -/
def kernelWitness128 : Fin 128 → BitVec 8 :=
  fun j ↦ BitVec.ofNat 8 (Nat.land (Nat.shiftRight kernelWitness128Nat (j.val * 8)) 0xff)

private def twistStepNat (w : Nat) : Nat :=
  let r := Nat.shiftRight w 3
  let tw := match Nat.land w 7 with
    | 0 => 0x00000000
    | 1 => 0x3b6e20c8
    | 2 => 0x76dc4190
    | 3 => 0x4db26158
    | 4 => 0xedb88320
    | 5 => 0xd6d6a3e8
    | 6 => 0x9b64c2b0
    | _ => 0xa00ae278
  Nat.xor r tw

private def mixOutStepNat (poolNat ptr rot b : Nat) : Nat × Nat × Nat :=
  let i' := (ptr + 31) % 32
  let oldW := getWNat poolNat i'
  let w0 := rol32Nat b rot
  let t1 := getWNat poolNat ((i' + 26) % 32)
  let t2 := getWNat poolNat ((i' + 19) % 32)
  let t3 := getWNat poolNat ((i' + 14) % 32)
  let t4 := getWNat poolNat ((i' + 7) % 32)
  let t5 := getWNat poolNat ((i' + 1) % 32)
  let w := Nat.xor w0 (Nat.xor oldW (Nat.xor (Nat.xor (Nat.xor (Nat.xor t1 t2) t3) t4) t5))
  let newW := twistStepNat w
  let poolNat' := Nat.xor poolNat (Nat.shiftLeft (Nat.xor oldW newW) (i' * 32))
  let rot' := (rot + if i' == 0 then 14 else 7) % 32
  (poolNat', i', rot')

private def mixOutLoopNat (bsNat : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, poolNat, _, _ => poolNat
  | rem + 1, idx, poolNat, ptr, rot =>
    let b := Nat.land (Nat.shiftRight bsNat (idx * 8)) 0xff
    let (poolNat', ptr', rot') := mixOutStepNat poolNat ptr rot b
    mixOutLoopNat bsNat rem (idx + 1) poolNat' ptr' rot'

private lemma twistStepNat_eq (w : BitVec 32) :
    BitVec.ofNat 32 (twistStepNat w.toNat) = twistStep w := by
  have hmod : Nat.land w.toNat 7 = w.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod w.toNat 3
  have hlt : w.toNat % 8 < 8 := Nat.mod_lt _ (by omega)
  have htw : (match Nat.land w.toNat 7 with
      | 0 => 0x00000000
      | 1 => 0x3b6e20c8
      | 2 => 0x76dc4190
      | 3 => 0x4db26158
      | 4 => 0xedb88320
      | 5 => 0xd6d6a3e8
      | 6 => 0x9b64c2b0
      | _ => 0xa00ae278) = (twistTable ⟨w.toNat % 8, hlt⟩).toNat := by
    rw [hmod]
    generalize w.toNat % 8 = v at hlt ⊢
    match v, hlt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  unfold twistStepNat
  rw [twistStep_eq, htw]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and, nat_xor_eq, Nat.testBit_xor, nat_shiftRight_eq,
    Nat.testBit_shiftRight, Nat.add_comm]
  rfl

private lemma twistStepNat_lt {w : Nat} (hw : w < 2 ^ 32) : twistStepNat w < 2 ^ 32 := by
  unfold twistStepNat
  rw [nat_xor_eq]
  have h1 : Nat.shiftRight w 3 < 2 ^ 32 := by
    rw [nat_shiftRight_eq, Nat.shiftRight_eq_div_pow]; omega
  have h2 : (match Nat.land w 7 with
      | 0 => 0x00000000 | 1 => 0x3b6e20c8 | 2 => 0x76dc4190 | 3 => 0x4db26158
      | 4 => 0xedb88320 | 5 => 0xd6d6a3e8 | 6 => 0x9b64c2b0 | _ => 0xa00ae278) < 2 ^ 32 := by
    split <;> omega
  exact Nat.xor_lt_two_pow h1 h2

private lemma getWBV_mixOutStepNat (poolNat : Nat) (ptr : Fin outputPoolParams.poolWords)
    (rot : Fin 32) (b : Nat) (hb : b < 256) :
    let res := mixOutStepNat poolNat ptr.val rot.val b
    let s' := mixPoolByte .left ⟨fun j ↦ getWBV poolNat j.val, ptr, rot, 0⟩ (BitVec.ofNat 8 b)
    (∀ j : Fin outputPoolParams.poolWords, getWBV res.1 j.val = s'.pool j) ∧
      res.2.1 = s'.addPtr.val ∧ res.2.2 = s'.inputRotate.val := by
  dsimp only [mixOutStepNat]
  have hp_lt : ptr.val < 32 := ptr.isLt
  have hi'_eq : (prevPtr outputPoolParams ptr).val = (ptr.val + 31) % 32 := by
    simp only [prevPtr_val, outputPoolParams_poolWords]; omega
  set i' := (ptr.val + 31) % 32
  set oldW := getWNat poolNat i'
  set w0 := rol32Nat b rot.val
  set t1 := getWNat poolNat ((i' + 26) % 32)
  set t2 := getWNat poolNat ((i' + 19) % 32)
  set t3 := getWNat poolNat ((i' + 14) % 32)
  set t4 := getWNat poolNat ((i' + 7) % 32)
  set t5 := getWNat poolNat ((i' + 1) % 32)
  set w := Nat.xor w0 (Nat.xor oldW (Nat.xor (Nat.xor (Nat.xor (Nat.xor t1 t2) t3) t4) t5))
  set newW := twistStepNat w
  have hw0_lt : w0 < 2 ^ 32 := rol32Nat_lt b rot.val
  have hget_lt : ∀ k : Nat, getWNat poolNat k < 2 ^ 32 := fun k ↦ by
    rw [getWNat_eq, land_mask32]; exact Nat.mod_lt _ (by omega)
  have hold_lt : oldW < 2 ^ 32 := hget_lt _
  have ht1_lt : t1 < 2 ^ 32 := hget_lt _
  have ht2_lt : t2 < 2 ^ 32 := hget_lt _
  have ht3_lt : t3 < 2 ^ 32 := hget_lt _
  have ht4_lt : t4 < 2 ^ 32 := hget_lt _
  have ht5_lt : t5 < 2 ^ 32 := hget_lt _
  have hw_lt : w < 2 ^ 32 := by
    unfold w; simp only [nat_xor_eq]
    exact Nat.xor_lt_two_pow hw0_lt (Nat.xor_lt_two_pow hold_lt
      (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
        (Nat.xor_lt_two_pow ht1_lt ht2_lt) ht3_lt) ht4_lt) ht5_lt))
  have hnew_lt : newW < 2 ^ 32 := twistStepNat_lt hw_lt
  have hdiff_lt : Nat.xor oldW newW < 2 ^ 32 := by
    rw [nat_xor_eq]; exact Nat.xor_lt_two_pow hold_lt hnew_lt
  refine ⟨fun j ↦ ?_, by rw [mixPoolByte_addPtr]; exact hi'_eq.symm, ?_⟩
  · rw [mixPoolByte_pool, getWBV_xor, getWBV_shiftLeft_word hdiff_lt]
    by_cases hj : j = prevPtr outputPoolParams ptr
    · subst hj
      rw [ite_eq_left rfl, ite_eq_left hi'_eq]
      have hxor_bv : BitVec.ofNat 32 (Nat.xor oldW newW) =
          getWBV poolNat i' ^^^ BitVec.ofNat 32 newW := by
        rw [getWBV_eq_ofNat]
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [oldW, BitVec.getLsbD_ofNat, BitVec.getLsbD_xor, hk, decide_true,
          Bool.true_and, nat_xor_eq, Nat.testBit_xor]
      rw [hxor_bv, ← hi'_eq, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      have hw_bv : BitVec.ofNat 32 w =
          rotateWord .left (BitVec.setWidth 32 (BitVec.ofNat 8 b)) rot.val ^^^
          getWBV poolNat (prevPtr outputPoolParams ptr).val ^^^
          tapXor (fun j : Fin outputPoolParams.poolWords ↦ getWBV poolNat j.val)
            (prevPtr outputPoolParams ptr) := by
        have hw0_bv : BitVec.ofNat 32 w0 =
            rotateWord .left (BitVec.setWidth 32 (BitVec.ofNat 8 b)) rot.val := by
          have hb_bv : (BitVec.setWidth 32 (BitVec.ofNat 8 b)).toNat = b := by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 8),
              Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
          have hrot := ofNat_rotAdjNat .right (BitVec.setWidth 32 (BitVec.ofNat 8 b)) rot.val
          simpa [rotAdjNat_right, rotateWordInv_right, rotateWord_left, hb_bv, w0] using hrot
        have hof_xor : ∀ a c : Nat, BitVec.ofNat 32 (Nat.xor a c) =
            BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 c := by
          intro a c; apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_xor, hk, decide_true, Bool.true_and,
            nat_xor_eq, Nat.testBit_xor]
        have htap_idx : ∀ tap : Nat,
            (tapIndex outputPoolParams (prevPtr outputPoolParams ptr) tap).val =
              (i' + tap) % 32 := by
          intro tap
          change ((prevPtr outputPoolParams ptr).val + tap) % 32 = (i' + tap) % 32
          rw [hi'_eq]
        simp only [w, hof_xor, hw0_bv, tapXor_eq, htap_idx, hi'_eq]
        change _ ^^^ (BitVec.ofNat 32 (getWNat poolNat i') ^^^
          (BitVec.ofNat 32 (getWNat poolNat ((i' + 26) % 32)) ^^^
           BitVec.ofNat 32 (getWNat poolNat ((i' + 19) % 32)) ^^^
           BitVec.ofNat 32 (getWNat poolNat ((i' + 14) % 32)) ^^^
           BitVec.ofNat 32 (getWNat poolNat ((i' + 7) % 32)) ^^^
           BitVec.ofNat 32 (getWNat poolNat ((i' + 1) % 32)))) =
          _ ^^^ getWBV poolNat i' ^^^
          (getWBV poolNat ((i' + 26) % 32) ^^^ getWBV poolNat ((i' + 19) % 32) ^^^
           getWBV poolNat ((i' + 14) % 32) ^^^ getWBV poolNat ((i' + 7) % 32) ^^^
           getWBV poolNat ((i' + 1) % 32))
        simp only [← getWBV_eq_ofNat, BitVec.xor_assoc]
      have hw_toNat : (BitVec.ofNat 32 w).toNat = w := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
      rw [← hw_bv, ← twistStepNat_eq (BitVec.ofNat 32 w), hw_toNat]
    · have hjne : j.val ≠ i' := fun h ↦ hj (Fin.ext (h.trans hi'_eq.symm))
      rw [ite_eq_right hj, ite_eq_right hjne, BitVec.xor_zero]
  · rw [mixPoolByte_inputRotate, nextRotate_val, hi'_eq]
    by_cases h0 : i' = 0
    · simp [h0]
    · have hbeq : (i' == 0) = false := beq_false_of_ne h0
      simp [h0, hbeq]

private lemma mixOutLoopNat_eq (bsNat : Nat) (rem idx poolNat : Nat)
    (ptr : Fin outputPoolParams.poolWords) (rot : Fin 32) :
    let bs : List (BitVec 8) :=
      List.ofFn fun k : Fin rem ↦
        BitVec.ofNat 8 (Nat.land (Nat.shiftRight bsNat ((idx + k.val) * 8)) 0xff)
    let res := mixOutLoopNat bsNat rem idx poolNat ptr.val rot.val
    let s' := mixPoolBytes .left ⟨fun j ↦ getWBV poolNat j.val, ptr, rot, 0⟩ bs
    ∀ j : Fin outputPoolParams.poolWords, getWBV res j.val = s'.pool j := by
  induction rem generalizing idx poolNat ptr rot with
  | zero =>
    dsimp only
    intro j
    rfl
  | succ rem ih =>
    dsimp only
    intro j
    set b := Nat.land (Nat.shiftRight bsNat (idx * 8)) 0xff
    have hb : b < 256 := by
      change Nat.land _ 0xff < 256; rw [land_mask8]; exact Nat.mod_lt _ (by omega)
    have hstep := getWBV_mixOutStepNat poolNat ptr rot b hb
    set res1 := mixOutStepNat poolNat ptr.val rot.val b
    set s1 := mixPoolByte .left ⟨fun j ↦ getWBV poolNat j.val, ptr, rot, 0⟩ (BitVec.ofNat 8 b)
    have hlist :
        (List.ofFn fun k : Fin (rem + 1) ↦
          BitVec.ofNat 8 (Nat.land (Nat.shiftRight bsNat ((idx + k.val) * 8)) 0xff)) =
        BitVec.ofNat 8 b ::
          List.ofFn fun k : Fin rem ↦
            BitVec.ofNat 8 (Nat.land (Nat.shiftRight bsNat ((idx + 1 + k.val) * 8)) 0xff) := by
      rw [List.ofFn_succ]
      congr 1
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_ofFn, Fin.val_succ]
      congr 3; omega
    dsimp only [mixOutLoopNat]
    rw [hlist, mixPoolBytes_cons]
    have hs1_eq : s1 = ⟨fun j ↦ getWBV res1.1 j.val, s1.addPtr, s1.inputRotate, 0⟩ := by
      refine EntropyStore.ext ?_ rfl rfl rfl
      funext w
      exact (hstep.1 w).symm
    have hih := ih (idx + 1) res1.1 s1.addPtr s1.inputRotate j
    rw [← hstep.2.1, ← hstep.2.2, ← hs1_eq] at hih
    exact hih

private lemma mixOutLoopNat_witness128 :
    mixOutLoopNat kernelWitness128Nat 128 0 0 0 0 = 0 := by
  decide

/-- The 128-byte kernel witness is nonzero (its byte `0` equals `0x5a`). -/
theorem kernelWitness128_ne_zero : kernelWitness128 ≠ fun _ ↦ 0#8 := by
  intro h
  have h0 := congrFun h ⟨0, by decide⟩
  have hval : kernelWitness128 ⟨0, by decide⟩ = 0x5a#8 := by decide
  rw [hval] at h0
  exact absurd h0 (by decide)

private lemma getWBV_zero (idx : Nat) : getWBV 0 idx = 0#32 := by
  rw [getWBV_eq_ofNat]
  have h0 : getWNat 0 idx = 0 := by
    rw [getWNat_eq, nat_land_eq, nat_shiftRight_eq, Nat.zero_shiftRight, Nat.zero_and]
  rw [h0]

/-- Mixing `kernelWitness128` into the all-zero 32-word output pool under `rol32` returns the
all-zero pool. -/
theorem mixPoolBytesVec_kernelWitness128_eq_zero :
    mixPoolBytesVec .left ⟨0, by decide⟩ ⟨0, by decide⟩
      (zeroPool outputPoolParams) kernelWitness128 = zeroPool outputPoolParams := by
  funext j
  have hloop := mixOutLoopNat_eq kernelWitness128Nat 128 0 0 ⟨0, by decide⟩ ⟨0, by decide⟩ j
  have hzero_pool : (fun w : Fin outputPoolParams.poolWords ↦ getWBV 0 w.val) =
      zeroPool outputPoolParams := by
    funext w
    exact getWBV_zero w.val
  have hzero_list :
      (List.ofFn fun k : Fin 128 ↦
        BitVec.ofNat 8 (Nat.land (Nat.shiftRight kernelWitness128Nat ((0 + k.val) * 8)) 0xff)) =
      List.ofFn kernelWitness128 := by
    congr 1
    funext k
    simp only [kernelWitness128, Nat.zero_add]
  dsimp only at hloop
  rw [hzero_pool, hzero_list, mixOutLoopNat_witness128] at hloop
  rw [mixPoolBytesVec_eq, ← hloop, getWBV_zero]
  rfl

/-- **Formula-1 SAT at `k = 128` under Linux kernel `rol32`** (sharpness beyond the paper's 88-byte
horizon and strictly sharper than the 129-byte pigeonhole bound): two distinct 128-byte inputs
collide on the 32-word output pool under `rol32`. -/
theorem formula1_sat_outputPool_128_rol32 :
    Formula1Sat outputPoolParams .left ⟨0, by decide⟩ ⟨0, by decide⟩ 128 :=
  (formula1Sat_iff_exists_nonzero_kernel outputPoolParams .left ⟨0, by decide⟩ ⟨0, by decide⟩
    128).mpr ⟨kernelWitness128, kernelWitness128_ne_zero,
      mixPoolBytesVec_kernelWitness128_eq_zero⟩

/-- **Formula-1 SAT for every `k ≥ 128` under Linux kernel `rol32`**. -/
theorem formula1_sat_outputPool_ge_128_rol32 {k : Nat} (hk : 128 ≤ k) :
    Formula1Sat outputPoolParams .left ⟨0, by decide⟩ ⟨0, by decide⟩ k := by
  by_contra hunsat
  exact not_formula1Sat_of_le hk hunsat formula1_sat_outputPool_128_rol32

/-- **Formula-1 Tseitin CNF SAT for every `k ≥ 128` under Linux kernel `rol32`**. -/
theorem formula1CNF_sat_outputPool_ge_128_rol32 {k : Nat} (hk : 128 ≤ k) :
    (formula1CNF outputPoolParams .left ⟨0, by decide⟩ ⟨0, by decide⟩ k).Satisfiable :=
  (satisfiable_formula1CNF_iff outputPoolParams .left ⟨0, by decide⟩ ⟨0, by decide⟩ k).mpr
    (formula1_sat_outputPool_ge_128_rol32 hk)

/-- **Formula-1 SAT for every `k ≥ 129` under BOTH rotation modes** (pigeonhole threshold). -/
theorem formula1_sat_outputPool_ge_129 (mode : RotationMode)
    (ptr : Fin outputPoolParams.poolWords) (rot : Fin 32) {k : Nat} (hk : 129 ≤ k) :
    Formula1Sat outputPoolParams mode ptr rot k :=
  formula1Sat_of_four_mul_lt outputPoolParams mode ptr rot (by
    change 4 * 32 < k; omega)

/-! ### Formula-2 SAT for `1 ≤ k ≤ 288` and all `k ≥ 1` (`eq:2`, `main.tex:352, 362`) -/

/-- **Formula-2 SAT on the output pool for every `k ≥ 1` (`eq:2`, `main.tex:352, 362`)**. -/
theorem formula2_sat_outputPool_of_pos (mode : RotationMode)
    (ptr : Fin outputPoolParams.poolWords) (rot : Fin 32) {k : Nat} (hk : 1 ≤ k) :
    Formula2Sat outputPoolParams mode ptr rot k :=
  formula2Sat_of_pos outputPoolParams_validTaps mode ptr rot hk

/-- **Formula-2 Tseitin CNF SAT on the output pool for every `k ≥ 1`**
(`eq:2`, `main.tex:352, 362`). -/
theorem formula2CNF_sat_outputPool_of_pos (mode : RotationMode)
    (ptr : Fin outputPoolParams.poolWords) (rot : Fin 32) {k : Nat} (hk : 1 ≤ k) :
    (formula2CNF outputPoolParams mode ptr rot k).Satisfiable :=
  (satisfiable_formula2CNF_iff outputPoolParams mode ptr rot k).mpr
    (formula2_sat_outputPool_of_pos mode ptr rot hk)

/-- **Paper's Formula-2 semantic benchmark range (`1 ≤ k ≤ 288`, `main.tex:362`)**:
Formula-2 is satisfiable on the 32-word output pool for every byte length `k.val + 1 ∈ [1, 288]`
under both rotation modes. -/
theorem formula2_sat_outputPool_1_to_288 (mode : RotationMode)
    (ptr : Fin outputPoolParams.poolWords) (rot : Fin 32) (k : Fin 288) :
    Formula2Sat outputPoolParams mode ptr rot (k.val + 1) :=
  formula2_sat_outputPool_of_pos mode ptr rot (Nat.succ_pos k.val)

/-- **Paper's Formula-2 Tseitin CNF benchmark range (`1 ≤ k ≤ 288`, `main.tex:362`)**:
the Tseitin CNF `formula2CNF` is satisfiable on the 32-word output pool for every byte length
`k.val + 1 ∈ [1, 288]` under both rotation modes. -/
theorem formula2CNF_sat_outputPool_1_to_288 (mode : RotationMode)
    (ptr : Fin outputPoolParams.poolWords) (rot : Fin 32) (k : Fin 288) :
    (formula2CNF outputPoolParams mode ptr rot (k.val + 1)).Satisfiable :=
  formula2CNF_sat_outputPool_of_pos mode ptr rot (Nat.succ_pos k.val)

/-- **Formula-2 SAT on the 4096-bit input pool for every `k ≥ 1`**. -/
theorem formula2_sat_inputPool_of_pos (mode : RotationMode)
    (ptr : Fin inputPoolParams.poolWords) (rot : Fin 32) {k : Nat} (hk : 1 ≤ k) :
    Formula2Sat inputPoolParams mode ptr rot k :=
  formula2Sat_of_pos inputPoolParams_validTaps mode ptr rot hk

/-- **Formula-2 Tseitin CNF SAT on the 4096-bit input pool for every `k ≥ 1`**. -/
theorem formula2CNF_sat_inputPool_of_pos (mode : RotationMode)
    (ptr : Fin inputPoolParams.poolWords) (rot : Fin 32) {k : Nat} (hk : 1 ≤ k) :
    (formula2CNF inputPoolParams mode ptr rot k).Satisfiable :=
  (satisfiable_formula2CNF_iff inputPoolParams mode ptr rot k).mpr
    (formula2_sat_inputPool_of_pos mode ptr rot hk)

/-! ### Combined entropy preservation for `k ≤ 88` (`main.tex:155–167, 250, 361`) -/

/-- **Combined Shannon and min-entropy preservation on the output pool (`k ≤ 88`)**:
for both rotation modes, any `k ≤ 88`, any pool distribution `μ`, and any independent `k`-byte
input distribution `ν`, mixing preserves both the pool's Shannon entropy and min-entropy as well
as the full Shannon entropy of the input source `ν`. -/
theorem entropy_preservation_outputPool_le_88 (mode : RotationMode) {k : Nat} (hk : k ≤ 88)
    (μ : PMF (PoolState outputPoolParams)) (ν : PMF (Fin k → BitVec 8)) :
    let out := ν.bind fun bs ↦ μ.bind fun pool ↦
      PMF.pure (mixPoolBytesVec mode ⟨0, by decide⟩ ⟨0, by decide⟩ pool bs)
    shannonEntropy μ ≤ shannonEntropy out ∧
    minEntropy μ ≤ minEntropy out ∧
    shannonEntropy ν ≤ shannonEntropy out := by
  refine ⟨entropy_le_mixPoolBytesVec_independent outputPoolParams_validTaps mode
      ⟨0, by decide⟩ ⟨0, by decide⟩ μ ν,
    minEntropy_le_mixPoolBytesVec_independent outputPoolParams_validTaps mode
      ⟨0, by decide⟩ ⟨0, by decide⟩ μ ν, ?_⟩
  have hinj := (not_formula1Sat_iff_forall_injective outputPoolParams mode
    ⟨0, by decide⟩ ⟨0, by decide⟩ k).mp (formula1_unsat_outputPool_le_88 mode hk)
  exact entropy_input_le_mixPoolBytesVec_of_injective mode ⟨0, by decide⟩ ⟨0, by decide⟩ hinj μ ν

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Unconditional non-degenerate witness showing that both Linux PRNG pool configurations satisfy
`ValidTaps`, have distinct `tap5` positions, admit nontrivial 1-byte fixed points, and witness the
`rol32 ≠ ror32` discrepancy at `main.tex:275–276`. -/
theorem witness_linuxPRNG_pools :
    inputPoolParams.ValidTaps ∧
    outputPoolParams.ValidTaps ∧
    rol32 1#32 7 ≠ ror32 1#32 7 ∧
    (∃ x : PoolState outputPoolParams, x ≠ zeroPool outputPoolParams ∧
      mixPoolBytesVec .left ⟨0, by decide⟩ ⟨0, by decide⟩ x (fun _ : Fin 1 ↦ 1#8) = x) := by
  refine ⟨inputPoolParams_validTaps, outputPoolParams_validTaps, rol32_ne_ror32, ?_⟩
  exact exists_nontrivial_fixedPoint_one_byte outputPoolParams_validTaps .left
    ⟨0, by decide⟩ ⟨0, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩ 1#8 (by decide)

end Papers.arxiv_2312_03369
