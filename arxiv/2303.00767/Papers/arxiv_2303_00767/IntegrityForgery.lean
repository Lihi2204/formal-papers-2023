module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Irene García Cid, Laura Ortiz Martín,
   David Domingo Martín, Rodrigo Martín Sánchez-Ledesma, Juan Pedro Brito Méndez, Vicente Martín
   Ayuso, "A Feasible Hybrid Quantum-Assisted Digital Signature for Arbitrary Message Length",
   arXiv:2303.00767, https://arxiv.org/abs/2303.00767. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2303_00767.Protocol
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Integrity and Forgery Analysis of the Hybrid Q-DS Protocol

This module formalizes Section II.A (Integrity, Table I, `main.tex:194-215`) and Section II.B
(Forgery, Table II, `main.tex:217-246`) of `arXiv:2303.00767` (García Cid et al., 2023), together
with the One-Time Pad ciphertext uniformity property (`main.tex:278`).

## Main definitions

- `keyGuessProb`: Bob's exact probability `1 / 2^(l / 2)` of guessing all `l / 2` unknown bits of
  Charlie's key `k_2` (`main.tex:241`).

## Main results

- `integrity_otp_block_ne_iff`, `integrity_charlie_mismatchCount_eq`,
  `integrity_charlie_rejects_of_known_diff`, `integrity_zero_threshold_forces_known_preimage`:
  exact error propagation and detection under message tampering (Table I, `main.tex:194-214`).
- `integrity_counterexample_unknown_blocks_only`: sharp counterexample showing that differing
  solely on Charlie's unknown blocks of `k_1` does not cause rejection even with injective `h_p`
  and `t_C = 0` (see `README.md` `## Formalization Notes`).
- `forgery_charlie_mismatchCount_eq`, `forgery_charlie_rejects_of_wrong_blocks`,
  `forgery_zero_threshold_forces_exact_key`: exact detection of forged keys `K ≠ k_2` (Table II,
  `main.tex:217-237`).
- `prob_guess_unknown_bits`, `prob_guess_unknown_blocks`, `keyGuessProb_strictAnti_even`,
  `keyGuessProb_112_bounds`, `keyGuessProb_256_bounds`: exact key-guessing probability and the
  paper's `l = 112` and `l = 256` numerical bounds (`main.tex:241-242`).
- `key_extraction_without_block_hash`, `block_hash_key_recovery_iff_preimage`,
  `otp_ciphertext_uniform_of_uniform_key`: why block hashing prevents direct OTP key extraction and
  reduces key recovery to block-hash preimage finding (`main.tex:243-244,278`).
-/

public section

namespace Papers.arxiv_2303_00767

open Cslib Cslib.BitString

/-! ### Section II.A: Integrity Analysis (Table I, `main.tex:194-215`) -/

/-- Step 3 of Table I (`main.tex:206,213`): OTP encryption preserves blockwise inequality, so
`c_a` and `c_c` disagree on block `j` iff `h(m)` and `h(M)` disagree on block `j`. -/
theorem integrity_otp_block_ne_iff {Msg : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (k₁ k₂ : BitString (n * b))
    (m M : Msg) (j : Fin n ⊕ Fin n) :
    splitBlocks (otpEncrypt (combinedKey k₁ k₂) (h M)) j ≠
      splitBlocks (otpEncrypt (combinedKey k₁ k₂) (h m)) j ↔
        splitBlocks (h M) j ≠ splitBlocks (h m) j := by
  simp only [splitBlocks_otpEncrypt, ne_eq, add_left_inj]

/-- Under a collision-free (injective) block hash `h_p`, the number of mismatches Charlie observes
when Bob tampers with `m → M` while keeping `S_a` equals the number of blocks in
`charlieKnownBlocks γ_b` where `h(M)` differs from `h(m)` (`main.tex:196-214`). -/
theorem integrity_charlie_mismatchCount_eq {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (m M : Msg) :
    mismatchCount (charlieExpectedSig h hp k₁ k₂ γb M) (sign h hp k₁ k₂ m) =
      ((charlieKnownBlocks γb).filter fun j ↦ splitBlocks (h M) j ≠ splitBlocks (h m) j).card := by
  rw [mismatchCount_charlieExpectedSig]
  congr 1
  ext j
  simp only [Finset.mem_filter, sign_apply, ne_eq, hhp.eq_iff, splitBlocks_otpEncrypt, add_left_inj]

/-- Integrity detection theorem (Table I, `main.tex:196-214`): if `h(M)` and `h(m)` differ on
strictly more than `tC` blocks known to Charlie and `h_p` is injective, Charlie rejects
`(M, S_a)`. -/
theorem integrity_charlie_rejects_of_known_diff {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (tC : ℕ) (m M : Msg)
    (hdiff : tC <
      ((charlieKnownBlocks γb).filter fun j ↦ splitBlocks (h M) j ≠ splitBlocks (h m) j).card) :
    ¬ charlieAccepts h hp k₁ k₂ γb tC M (sign h hp k₁ k₂ m) := by
  rw [charlieAccepts_iff_mismatchCount, integrity_charlie_mismatchCount_eq h hhp]
  exact not_le.mpr hdiff

/-- Under zero-error verification (`tC = 0`) and injective `h_p`, any modification `M` whose hash
differs from `h(m)` in the second half (`sndBits`, corresponding to `k_2`, which Charlie knows in
full) is deterministically rejected by Charlie. -/
theorem integrity_charlie_rejects_of_snd_diff {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (m M : Msg) (hsnd : sndBits (h M) ≠ sndBits (h m)) :
    ¬ charlieAccepts h hp k₁ k₂ γb 0 M (sign h hp k₁ k₂ m) := by
  have hex : ∃ i : Fin n, block (sndBits (h M)) i ≠ block (sndBits (h m)) i := by
    by_contra hall
    push Not at hall
    apply hsnd
    have hb : block (sndBits (h M)) = block (sndBits (h m)) := funext hall
    simpa [blocksEquiv_symm_block] using congrArg (blocksEquiv (m := n) (k := b)).symm hb
  rcases hex with ⟨i, hi⟩
  apply integrity_charlie_rejects_of_known_diff h hhp k₁ k₂ γb 0 m M
  refine Finset.card_pos.mpr ⟨Sum.inr i, ?_⟩
  simp [hi]

/-- Under zero-error verification (`tC = 0`) and injective `h_p`, if Charlie accepts `(M, S_a)`,
then `h(M)` and `h(m)` must agree on all `n / 2 + n` blocks known to Charlie (in particular,
`sndBits (h M) = sndBits (h m)`). -/
theorem integrity_zero_threshold_forces_known_preimage {Msg Digest : Type*} [DecidableEq Digest]
    {n b : ℕ} (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (m M : Msg) (hacc : charlieAccepts h hp k₁ k₂ γb 0 M (sign h hp k₁ k₂ m)) :
    (∀ j ∈ charlieKnownBlocks γb, splitBlocks (h M) j = splitBlocks (h m) j) ∧
      sndBits (h M) = sndBits (h m) := by
  rw [charlieAccepts_iff_mismatchCount, integrity_charlie_mismatchCount_eq h hhp, Nat.le_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hacc
  have hall : ∀ j ∈ charlieKnownBlocks γb, splitBlocks (h M) j = splitBlocks (h m) j := by
    intro j hj
    exact not_ne_iff.mp (hacc hj)
  refine ⟨hall, ?_⟩
  have hb : block (sndBits (h M)) = block (sndBits (h m)) := by
    funext i
    simpa [splitBlocks_inr] using hall (Sum.inr i) (mem_charlieKnownBlocks_inr γb i)
  simpa [blocksEquiv_symm_block] using congrArg (blocksEquiv (m := n) (k := b)).symm hb

/-- Without assuming `h_p` injective: if `h(M)` differs from `h(m)` on some block known to Charlie
yet Charlie accepts `(M, S_a)` with `tC = 0`, then `h_p` exhibits an explicit collision. -/
theorem integrity_zero_threshold_forces_partial_hash_collision {Msg Digest : Type*}
    [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (m M : Msg) (hacc : charlieAccepts h hp k₁ k₂ γb 0 M (sign h hp k₁ k₂ m))
    {j : Fin n ⊕ Fin n} (hj : j ∈ charlieKnownBlocks γb)
    (hdiff : splitBlocks (h M) j ≠ splitBlocks (h m) j) :
    ∃ c₁ c₂ : BitString b, c₁ ≠ c₂ ∧ hp c₁ = hp c₂ := by
  rw [charlieAccepts_iff, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hacc
  have heq : sign h hp k₁ k₂ M j = sign h hp k₁ k₂ m j := not_ne_iff.mp (hacc hj)
  refine ⟨splitBlocks (otpEncrypt (combinedKey k₁ k₂) (h M)) j,
    splitBlocks (otpEncrypt (combinedKey k₁ k₂) (h m)) j, ?_, ?_⟩
  · exact (integrity_otp_block_ne_iff h k₁ k₂ m M j).mpr hdiff
  · simpa [sign_apply] using heq

/-- Counterexample for Table I / `main.tex:214` (logged in `README.md` `## Formalization Notes`):
mere `h(M) ≠ h(m)` does not force Charlie to reject even when `h_p` is injective and `tC = 0`, if
the discrepancy between `h(M)` and `h(m)` is confined strictly to the `n / 2` blocks of `k_1`
unknown to Charlie (`i ∉ exchangedIndices γ_b`). -/
theorem integrity_counterexample_unknown_blocks_only :
    ∃ (h : List Bool → BitString (4 * 2 + 4 * 2))
      (hp : BitString 2 → BitString 2)
      (k₁ k₂ : BitString (4 * 2))
      (γb : Equiv.Perm (Fin 4))
      (m M : List Bool),
      Function.Injective hp ∧ m ≠ M ∧ h M ≠ h m ∧
      charlieAccepts h hp k₁ k₂ γb 0 M (sign h hp k₁ k₂ m) := by
  let h : List Bool → BitString (4 * 2 + 4 * 2) := fun msg i ↦
    if msg = [true] ∧ i.val = 4 then true else false
  let k₁ : BitString (4 * 2) := fun i ↦ decide (i.val % 2 = 0)
  let k₂ : BitString (4 * 2) := fun i ↦ decide (i.val % 2 = 1)
  refine ⟨h, id, k₁, k₂, Equiv.swap 0 1, [false], [true], Function.injective_id, by decide, ?_,
    ?_⟩
  · intro heq
    have h4 := congrFun heq ⟨4, by decide⟩
    simp [h] at h4
  · rw [charlieAccepts_iff_mismatchCount,
    integrity_charlie_mismatchCount_eq h Function.injective_id]
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    push Not
    cases j with
    | inl i =>
      have hi : i.val < 2 := by
        have hmem := (mem_charlieKnownBlocks_inl_iff (Equiv.swap (0 : Fin 4) 1) i).mp hj
        rw [mem_exchangedIndices_iff, Equiv.symm_swap] at hmem
        by_contra hge
        have h0 : i ≠ (0 : Fin 4) := fun h ↦ hge (by simp [h])
        have h1 : i ≠ (1 : Fin 4) := fun h ↦ hge (by simp [h])
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1] at hmem
        omega
      ext r
      have hlt : (finProdFinEquiv (i, r)).val < 4 := by
        have hv : (finProdFinEquiv (i, r)).val = r.val + 2 * i.val := by
          simp [finProdFinEquiv]
        omega
      have hne4 : (finProdFinEquiv (i, r)).val ≠ 4 := Nat.ne_of_lt hlt
      simp [splitBlocks_inl, block_apply, fstBits_apply, h, hne4]
    | inr i =>
      ext r
      simp [splitBlocks_inr, block_apply, sndBits_apply, h]

/-! ### Section II.B: Forgery Analysis (Table II, `main.tex:217-246`) -/

/-- Step 3 of Table II (`main.tex:230,236`): when Bob signs tampered message `M` using a forged
key `k_f = k_1 || K`, block `Sum.inr i` of `c_f` agrees with Charlie's `c_c` iff `K` matches
`k_2` on block `i`. -/
theorem forgery_otp_inr_eq_iff {Msg : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (k₁ k₂ K : BitString (n * b))
    (M : Msg) (i : Fin n) :
    splitBlocks (otpEncrypt (combinedKey k₁ K) (h M)) (Sum.inr i) =
      splitBlocks (otpEncrypt (combinedKey k₁ k₂) (h M)) (Sum.inr i) ↔
        block K i = block k₂ i := by
  simp only [splitBlocks_otpEncrypt, splitBlocks_combinedKey_inr, add_right_inj]

/-- Under injective `h_p`, when Bob forges `S_f = sign(k_1, K, M)` for message `M`, the exact
number of mismatches Charlie detects equals the number of blocks where `K` differs from `k_2`
(Table II, `main.tex:222-237`). -/
theorem forgery_charlie_mismatchCount_eq {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ K : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (M : Msg) :
    mismatchCount (charlieExpectedSig h hp k₁ k₂ γb M) (sign h hp k₁ K M) =
      (Finset.univ.filter fun i : Fin n ↦ block K i ≠ block k₂ i).card := by
  rw [mismatchCount_charlieExpectedSig]
  refine Finset.card_bij (fun j _ ↦
      match j with
      | Sum.inl i => i
      | Sum.inr i => i) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, sign_apply, ne_eq, hhp.eq_iff, splitBlocks_otpEncrypt] at hj
    cases j with
    | inl i =>
      simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj
      exact False.elim hj.2
    | inr i =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      intro heq
      exact hj.2 (by simp [heq])
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter, sign_apply, ne_eq, hhp.eq_iff, splitBlocks_otpEncrypt] at hj₁ hj₂
    cases j₁ with
    | inl i₁ =>
      simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj₁
      exact False.elim hj₁.2
    | inr i₁ =>
      cases j₂ with
      | inl i₂ =>
        simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj₂
        exact False.elim hj₂.2
      | inr i₂ =>
        exact congrArg Sum.inr heq
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi
    refine ⟨Sum.inr i, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_charlieKnownBlocks_inr, true_and, sign_apply, ne_eq,
      hhp.eq_iff, splitBlocks_otpEncrypt, splitBlocks_combinedKey_inr, add_right_inj]
    exact Ne.symm hi

/-- Forgery detection theorem (Table II, `main.tex:222-237`): if `K` differs from `k_2` on strictly
more than `tC` blocks and `h_p` is injective, Charlie rejects Bob's forged `(M, S_f)`. -/
theorem forgery_charlie_rejects_of_wrong_blocks {Msg Digest : Type*} [DecidableEq Digest]
    {n b : ℕ} (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ K : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (tC : ℕ) (M : Msg)
    (hdiff : tC < (Finset.univ.filter fun i : Fin n ↦ block K i ≠ block k₂ i).card) :
    ¬ charlieAccepts h hp k₁ k₂ γb tC M (sign h hp k₁ K M) := by
  rw [charlieAccepts_iff_mismatchCount, forgery_charlie_mismatchCount_eq h hhp]
  exact not_le.mpr hdiff

/-- Under zero-error verification (`tC = 0`) and injective `h_p`, if Charlie accepts Bob's forged
signature `(M, sign(k_1, K, M))`, then `K` must equal Charlie's entire secret key `k_2`
(`main.tex:236-238`). -/
theorem forgery_zero_threshold_forces_exact_key {Msg Digest : Type*} [DecidableEq Digest]
    {n b : ℕ} (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ K : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (M : Msg) (hacc : charlieAccepts h hp k₁ k₂ γb 0 M (sign h hp k₁ K M)) :
    K = k₂ := by
  rw [charlieAccepts_iff_mismatchCount, forgery_charlie_mismatchCount_eq h hhp, Nat.le_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hacc
  have hb : block K = block k₂ := by
    funext i
    exact not_ne_iff.mp (hacc (Finset.mem_univ i))
  simpa [blocksEquiv_symm_block] using congrArg (blocksEquiv (m := n) (k := b)).symm hb

/-- Without assuming `h_p` injective: if `K ≠ k_2` yet Charlie accepts Bob's forged
`(M, sign(k_1, K, M))` with `tC = 0`, then `h_p` has an explicit collision. -/
theorem forgery_zero_threshold_forces_partial_hash_collision {Msg Digest : Type*}
    [DecidableEq Digest] {n b : ℕ} (h : Msg → BitString (n * b + n * b))
    (hp : BitString b → Digest) (k₁ k₂ K : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (M : Msg) (hK : K ≠ k₂)
    (hacc : charlieAccepts h hp k₁ k₂ γb 0 M (sign h hp k₁ K M)) :
    ∃ c₁ c₂ : BitString b, c₁ ≠ c₂ ∧ hp c₁ = hp c₂ := by
  have hex : ∃ i : Fin n, block K i ≠ block k₂ i := by
    by_contra hall
    push Not at hall
    apply hK
    have hb : block K = block k₂ := funext hall
    simpa [blocksEquiv_symm_block] using congrArg (blocksEquiv (m := n) (k := b)).symm hb
  rcases hex with ⟨i, hi⟩
  rw [charlieAccepts_iff, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hacc
  have heq : sign h hp k₁ k₂ M (Sum.inr i) = sign h hp k₁ K M (Sum.inr i) :=
    not_ne_iff.mp (hacc (mem_charlieKnownBlocks_inr γb i))
  refine ⟨splitBlocks (otpEncrypt (combinedKey k₁ K) (h M)) (Sum.inr i),
    splitBlocks (otpEncrypt (combinedKey k₁ k₂) (h M)) (Sum.inr i), ?_, ?_⟩
  · exact mt (forgery_otp_inr_eq_iff h k₁ k₂ K M i).mp hi
  · simpa [sign_apply] using heq.symm

/-! ### Key-Guessing Probability (Section II.B Item 1, `main.tex:241-242`) -/

/-- Bob's probability of guessing all `l / 2` unknown independent random bits of `k_2`:
`P_guess = 1 / 2^(l / 2)` (`main.tex:241`). -/
noncomputable def keyGuessProb (l : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (l / 2)

/-- Under the uniform distribution on the `l / 2` unknown bits of `k_2`, any fixed guess `guess`
matches the secret bits with exact probability `1 / 2^(l / 2)` (`main.tex:241`). -/
theorem prob_guess_unknown_bits (l : ℕ) (guess : BitString (l / 2)) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString (l / 2))).toOuterMeasure
      {k | k = guess}).toReal = keyGuessProb l := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt :
      (Finset.univ.filter fun k : BitString (l / 2) ↦ k ∈ {k | k = guess}) = {guess} := by
    ext k
    simp
  rw [hfilt, Finset.card_singleton, BitString.card]
  simp [keyGuessProb]

/-- At the block level: over a uniformly random assignment to Bob's `n - n / 2` unknown blocks
(`{i // i ∉ exchangedIndices γ_c} → BitString b`), any fixed guess succeeds with exact probability
`1 / 2^((n - n / 2) * b)`. When `n` is even (`l = n * b`), this equals `keyGuessProb (n * b)`. -/
theorem prob_guess_unknown_blocks {n b : ℕ} (γc : Equiv.Perm (Fin n))
    (guess : {i : Fin n // i ∉ exchangedIndices γc} → BitString b) :
    ((Cslib.Probability.PMF.uniformOfFintype
        ({i : Fin n // i ∉ exchangedIndices γc} → BitString b)).toOuterMeasure
      {k | k = guess}).toReal = 1 / (2 : ℝ) ^ ((n - n / 2) * b) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt :
      (Finset.univ.filter fun k : {i : Fin n // i ∉ exchangedIndices γc} → BitString b ↦
        k ∈ {k | k = guess}) = {guess} := by
    ext k
    simp
  have hcard_dom :
      Fintype.card {i : Fin n // i ∉ exchangedIndices γc} = n - n / 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hsub : Fintype.card {i : Fin n // i ∈ exchangedIndices γc} = (exchangedIndices γc).card :=
      Fintype.card_coe (exchangedIndices γc)
    rw [hsub, card_exchangedIndices]
  have hcard_fn :
      Fintype.card ({i : Fin n // i ∉ exchangedIndices γc} → BitString b) =
        2 ^ ((n - n / 2) * b) := by
    rw [Fintype.card_fun, BitString.card, hcard_dom, ← pow_mul, mul_comm]
  rw [hfilt, Finset.card_singleton, hcard_fn]
  simp

/-- When `n` is even and `l = n * b`, the block-level unknown-key guessing probability equals
`keyGuessProb (n * b) = 1 / 2^(l / 2)`. -/
theorem prob_guess_unknown_blocks_even {n b : ℕ} (hn : Even n) (γc : Equiv.Perm (Fin n))
    (guess : {i : Fin n // i ∉ exchangedIndices γc} → BitString b) :
    ((Cslib.Probability.PMF.uniformOfFintype
        ({i : Fin n // i ∉ exchangedIndices γc} → BitString b)).toOuterMeasure
      {k | k = guess}).toReal = keyGuessProb (n * b) := by
  rw [prob_guess_unknown_blocks]
  have hdiv : (n - n / 2) * b = (n * b) / 2 := by
    rcases hn with ⟨m, rfl⟩
    have h1 : (m + m) / 2 = m := by omega
    have h2 : (m + m) * b = 2 * (m * b) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by decide)]
    have h3 : m + m - m = m := by omega
    rw [h3]
  rw [hdiv, keyGuessProb]

/-- Strictly larger even key lengths strictly decrease Bob's key-guessing probability
(`main.tex:242`). -/
theorem keyGuessProb_strictAnti_even {l₁ l₂ : ℕ} (h1 : Even l₁) (h2 : Even l₂) (hlt : l₁ < l₂) :
    keyGuessProb l₂ < keyGuessProb l₁ := by
  have hdiv : l₁ / 2 < l₂ / 2 := by
    rcases h1 with ⟨m₁, rfl⟩
    rcases h2 with ⟨m₂, rfl⟩
    omega
  rw [keyGuessProb, keyGuessProb]
  have hpow : (2 : ℝ) ^ (l₁ / 2) < (2 : ℝ) ^ (l₂ / 2) :=
    pow_lt_pow_right₀ (by norm_num) hdiv
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (l₁ / 2) := by positivity
  exact one_div_lt_one_div_of_lt hpos hpow

/-- Numerical verification for `l = 112` bits (`main.tex:242`):
`P_guess(112) = 2^(-56) ≈ 1.39 × 10^(-17)`, matching the paper's `≈ 10^(-17)`. -/
theorem keyGuessProb_112_bounds :
    (1 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) < keyGuessProb 112 ∧
      keyGuessProb 112 < (1.4 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) := by
  rw [keyGuessProb]
  norm_num

/-- Numerical verification for `l = 256` bits (`main.tex:242`):
`P_guess(256) = 2^(-128) ≈ 2.94 × 10^(-39)`, matching the paper's `≈ 3 · 10^(-39)`. -/
theorem keyGuessProb_256_bounds :
    (2.9 : ℝ) * (10 : ℝ) ^ (-39 : ℤ) < keyGuessProb 256 ∧
      keyGuessProb 256 < (3 : ℝ) * (10 : ℝ) ^ (-39 : ℤ) := by
  rw [keyGuessProb]
  norm_num

/-! ### Block Hashing, OTP Key Extraction Prevention, and Preimage Reduction
(Section II.B Items 2–3 & Section II.D, `main.tex:243-244,278`) -/

/-- Necessity of block hashing (`main.tex:243`): without block hashing, revealing `c_a` directly
along with `m` allows Bob to extract all of Charlie's secret key `k_2` deterministically by
undoing the OTP (`ENC_{h(m)}(c_a) = k_a`). -/
theorem key_extraction_without_block_hash {Msg : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (k₁ k₂ : BitString (n * b)) (m : Msg) :
    sndBits (otpEncrypt (h m) (otpEncrypt (combinedKey k₁ k₂) (h m))) = k₂ := by
  rw [otpEncrypt_recover_key, sndBits_combinedKey]

/-- Preimage reduction for key extraction (`main.tex:243-244`): finding a candidate block `cand`
that reproduces Alice's signature block `S_a(inr i)` is equivalent to finding a preimage `x` of
`S_a(inr i)` under `h_p` and XORing with the known digest block `block (sndBits (h m)) i`. -/
theorem block_hash_key_recovery_iff_preimage {Msg Digest : Type*} {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) (hp : BitString b → Digest)
    (k₁ k₂ : BitString (n * b)) (m : Msg) (i : Fin n) (cand : BitString b) :
    hp (block (sndBits (h m)) i + cand) = sign h hp k₁ k₂ m (Sum.inr i) ↔
      ∃ x : BitString b, hp x = sign h hp k₁ k₂ m (Sum.inr i) ∧
        cand = x + block (sndBits (h m)) i := by
  constructor
  · intro heq
    refine ⟨block (sndBits (h m)) i + cand, heq, ?_⟩
    rw [add_comm (block (sndBits (h m)) i + cand), BitString.add_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    rw [add_comm x, BitString.add_cancel_left]
    exact hx

/-- Under a uniformly random key `k : BitString w`, the OTP ciphertext `otpEncrypt k msg` is
uniformly distributed on `BitString w`, independently of `msg` (`main.tex:278`). -/
theorem otp_ciphertext_uniform_of_uniform_key (w : ℕ) (msg : BitString w) :
    (Cslib.Probability.PMF.uniformOfFintype (BitString w)).map (fun k ↦ otpEncrypt k msg) =
      Cslib.Probability.PMF.uniformOfFintype (BitString w) := by
  let e : BitString w ≃ BitString w :=
    { toFun := fun k ↦ otpEncrypt k msg
      invFun := fun c ↦ otpEncrypt c msg
      left_inv := fun k ↦ by
        dsimp only
        rw [otpEncrypt_comm (otpEncrypt k msg) msg, otpEncrypt_recover_key]
      right_inv := fun c ↦ by
        dsimp only
        rw [otpEncrypt_comm (otpEncrypt c msg) msg, otpEncrypt_recover_key] }
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e

/-- Unconditional non-degenerate witness demonstrating simultaneous integrity and forgery
rejection on concrete `n = 4, b = 2` parameters with `List Bool` messages, distinct keys, and
injective block hashing. -/
theorem integrity_forgery_nondegenerate_witness :
    ∃ (h : List Bool → BitString (4 * 2 + 4 * 2))
      (hp : BitString 2 → BitString 2)
      (k₁ k₂ K : BitString (4 * 2))
      (γb : Equiv.Perm (Fin 4))
      (m M : List Bool),
      Function.Injective hp ∧ m ≠ M ∧ K ≠ k₂ ∧
      ¬ charlieAccepts h hp k₁ k₂ γb 0 M (sign h hp k₁ k₂ m) ∧
      ¬ charlieAccepts h hp k₁ k₂ γb 0 M (sign h hp k₁ K M) := by
  let h : List Bool → BitString (4 * 2 + 4 * 2) := fun msg i ↦
    if msg = [true] ∧ i.val = 8 then true else false
  let k₁ : BitString (4 * 2) := fun i ↦ decide (i.val % 2 = 0)
  let k₂ : BitString (4 * 2) := fun i ↦ decide (i.val % 2 = 1)
  let K : BitString (4 * 2) := fun i ↦ if i.val = 0 then !(k₂ i) else k₂ i
  refine ⟨h, id, k₁, k₂, K, Equiv.swap 0 2, [false], [true], Function.injective_id, by decide, ?_,
    ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq ⟨0, by decide⟩
    simp [K, k₂] at h0
  · apply integrity_charlie_rejects_of_snd_diff h Function.injective_id k₁ k₂ (Equiv.swap 0 2)
      [false] [true]
    intro heq
    have h0 := congrFun heq ⟨0, by decide⟩
    simp [sndBits_apply, Fin.natAdd, h] at h0
  · apply forgery_charlie_rejects_of_wrong_blocks h Function.injective_id k₁ k₂ K (Equiv.swap 0 2)
      0 [true]
    refine Finset.card_pos.mpr ⟨⟨0, by decide⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    intro heq
    have h0 := congrFun heq ⟨0, by decide⟩
    simp [block_apply, K, k₂, finProdFinEquiv] at h0

end Papers.arxiv_2303_00767

end
